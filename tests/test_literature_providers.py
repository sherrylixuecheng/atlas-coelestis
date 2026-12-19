"""Offline checks for bibliographic provider adapters."""

import io
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch
import urllib.error
import urllib.parse

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts/literature"))
import providers  # noqa: E402


def response(data):
    return io.BytesIO(data if isinstance(data, bytes) else json.dumps(data).encode())


def query_of(mock, index=0):
    request = mock.call_args_list[index].args[0]
    return urllib.parse.parse_qs(urllib.parse.urlsplit(request.full_url).query)


def work(ident, title="Example"):
    return {
        "id": f"https://openalex.org/{ident}",
        "display_name": title,
        "doi": "https://doi.org/10.1234/ABC",
        "publication_year": 2021,
        "authorships": [{"author": {"display_name": "Ada Example"}}],
        "primary_location": {"landing_page_url": "https://example.org/paper"},
        "locations": [{"landing_page_url": "https://arxiv.org/abs/2101.12345v2"}],
        "type": "article",
        "is_retracted": False,
    }


class ProviderTests(unittest.TestCase):
    def test_public_normalizers(self):
        self.assertEqual(providers.normalize_doi("https://doi.org/10.1234/ABC"), "10.1234/abc")
        self.assertIsNone(providers.normalize_doi("not a DOI"))
        self.assertEqual(providers.normalize_arxiv("https://arxiv.org/pdf/2101.12345v2.pdf"), "2101.12345v2")
        self.assertEqual(providers.normalize_arxiv("10.48550/arXiv.hep-th/9901001"), "hep-th/9901001")
        self.assertEqual(providers.normalize_arxiv("https://doi.org/10.48550/arXiv.2101.12345"), "2101.12345")
        self.assertEqual(providers.normalize_openalex("https://openalex.org/w123"), "W123")
        self.assertIsNone(providers.normalize_openalex("https://evil.example/W123"))

    def test_crossref_normalizes_and_bounds(self):
        item = {
            "title": ["  A  title\n here "], "DOI": "10.48550/arXiv.2101.12345",
            "published": {"date-parts": [[2021, 2, 1]]},
            "author": [{"given": "Ada", "family": "Example"}, {"name": "Team"}],
            "type": "posted-content",
        }
        with patch.object(providers.urllib.request, "urlopen", return_value=response(
            {"message": {"items": [item, item]}}
        )) as urlopen:
            records = providers.search("crossref", "a & b", 1)
        self.assertEqual(len(records), 1)
        self.assertEqual(records[0], {
            "provider": "crossref", "title": "A title here",
            "doi": "10.48550/arxiv.2101.12345", "arxiv": "2101.12345",
            "openalex": None, "year": 2021, "authors": ["Ada Example", "Team"],
            "url": "https://doi.org/10.48550/arxiv.2101.12345",
            "publication_type": "posted-content",
        })
        self.assertEqual(query_of(urlopen), {"query.bibliographic": ["a & b"], "rows": ["1"]})
        self.assertEqual(urlopen.call_args.kwargs["timeout"], providers.TIMEOUT)

    def test_openalex_normalizes_and_uses_header_for_key(self):
        with patch.dict(providers.os.environ, {"OPENALEX_API_KEY": "secret-key"}), \
             patch.object(providers.urllib.request, "urlopen",
                          return_value=response({"results": [work("W123")]})) as urlopen:
            record = providers.search("openalex", "example", 10)[0]
        self.assertEqual(record["openalex"], "W123")
        self.assertEqual(record["doi"], "10.1234/abc")
        self.assertEqual(record["arxiv"], "2101.12345v2")
        self.assertEqual(record["authors"], ["Ada Example"])
        self.assertFalse(record["is_retracted"])
        self.assertEqual(record["publication_type"], "article")
        request = urlopen.call_args.args[0]
        self.assertNotIn("secret-key", request.full_url)
        self.assertEqual(request.get_header("Authorization"), "Bearer secret-key")
        self.assertNotIn("Authorization", request.headers)
        self.assertEqual(query_of(urlopen), {"search": ["example"], "per_page": ["10"]})

    def test_arxiv_atom_and_native_query(self):
        atom = b"""<feed xmlns="http://www.w3.org/2005/Atom" xmlns:arxiv="http://arxiv.org/schemas/atom">
          <entry><id>http://arxiv.org/abs/hep-th/9901001v1</id>
          <title> A title\n  here </title><published>1999-01-01T00:00:00Z</published>
          <author><name>Ada Example</name></author><arxiv:doi>10.1234/ABC</arxiv:doi></entry></feed>"""
        with patch.object(providers, "_last_arxiv_request", None), \
             patch.object(providers.urllib.request, "urlopen", return_value=response(atom)) as urlopen:
            record = providers.search("arxiv", "ti:example AND au:smith", 2)[0]
        self.assertEqual(record["title"], "A title here")
        self.assertEqual(record["arxiv"], "hep-th/9901001v1")
        self.assertEqual(record["doi"], "10.1234/abc")
        self.assertEqual(record["year"], 1999)
        self.assertEqual(record["url"], "https://arxiv.org/abs/hep-th/9901001v1")
        self.assertEqual(query_of(urlopen)["search_query"], ["ti:example AND au:smith"])
        with patch.object(providers, "_arxiv_results", return_value=[]) as fetch:
            providers.search("arxiv", "quantum mechanics", 1)
        self.assertEqual(urllib.parse.parse_qs(urllib.parse.urlsplit(fetch.call_args.args[0]).query)
                         ["search_query"], ["all:(quantum mechanics)"])

    def test_arxiv_throttles_repeated_requests(self):
        with patch.object(providers, "_last_arxiv_request", 10.0), \
             patch.object(providers.time, "monotonic", side_effect=[11.0, 13.0]), \
             patch.object(providers.time, "sleep") as sleep, \
             patch.object(providers.urllib.request, "urlopen", return_value=response(b"ok")):
            self.assertEqual(providers._get("https://export.arxiv.org/api/query", "arxiv"), b"ok")
        sleep.assert_called_once_with(2.0)

    def test_citations_references_preserve_source_order(self):
        responses = [
            response({"id": "https://openalex.org/W9", "referenced_works": ["https://openalex.org/W2", "https://openalex.org/W1",
                                           "https://openalex.org/W3"]}),
            response({"results": [work("W1"), work("W2")]}),
        ]
        with patch.object(providers.urllib.request, "urlopen", side_effect=responses) as urlopen:
            records = providers.citations("https://openalex.org/W9", "references", 2)
        self.assertEqual([r["openalex"] for r in records], ["W2", "W1"])
        self.assertEqual(urlopen.call_args_list[0].args[0].full_url, "https://api.openalex.org/works/W9")
        self.assertEqual(query_of(urlopen, 1), {"filter": ["openalex:W2|W1"], "per_page": ["2"]})

    def test_cited_by_and_empty_references(self):
        with patch.object(providers.urllib.request, "urlopen",
                          return_value=response({"results": [work("W1")]})) as urlopen:
            self.assertEqual(providers.citations("w9", "cited_by", 1)[0]["openalex"], "W1")
        self.assertEqual(query_of(urlopen), {"filter": ["cites:W9"], "per_page": ["1"]})
        with patch.object(providers.urllib.request, "urlopen",
                          return_value=response({"id": "https://openalex.org/W9", "referenced_works": []})) as urlopen:
            self.assertEqual(providers.citations("W9", "references", 1), [])
        self.assertEqual(urlopen.call_count, 1)

    def test_missing_batch_record_is_error(self):
        with patch.object(providers.urllib.request, "urlopen", side_effect=[
            response({"id": "https://openalex.org/W9", "referenced_works": ["https://openalex.org/W1"]}), response({"results": []})
        ]):
            with self.assertRaisesRegex(providers.ProviderError, "missing"):
                providers.citations("W9", "references", 1)

    def test_missing_openalex_id_is_error(self):
        for payload, operation in (
            ({"results": [{"display_name": "Missing ID"}]}, lambda: providers.search("openalex", "test", 1)),
            ({"referenced_works": []}, lambda: providers.citations("W9", "references", 1)),
        ):
            with self.subTest(payload=payload), patch.object(providers.urllib.request, "urlopen", return_value=response(payload)):
                with self.assertRaisesRegex(providers.ProviderError, "identifier"):
                    operation()

    def test_invalid_inputs_do_not_request(self):
        with patch.object(providers.urllib.request, "urlopen") as urlopen:
            for limit in (0, 101, -1, True, "1"):
                with self.subTest(limit=limit), self.assertRaises(ValueError):
                    providers.search("crossref", "test", limit)
            for provider, query in (("unknown", "a"), ("crossref", ""), ("arxiv", None)):
                with self.subTest(provider=provider), self.assertRaises(ValueError):
                    providers.search(provider, query, 1)
            for ident, relation in (("https://evil.example/W1", "references"), ("W1", "other")):
                with self.subTest(ident=ident), self.assertRaises(ValueError):
                    providers.citations(ident, relation, 1)
            urlopen.assert_not_called()

    def test_errors_do_not_expose_url_body_or_credentials(self):
        err = urllib.error.HTTPError("https://example.org/?key=secret", 429, "secret", {}, None)
        for failure, message in ((err, "HTTP 429"), (urllib.error.URLError("secret"), "network request failed")):
            with self.subTest(message=message), patch.object(providers.urllib.request, "urlopen", side_effect=failure):
                with self.assertRaisesRegex(providers.ProviderError, message) as caught:
                    providers.search("openalex", "secret", 1)
                self.assertNotIn("secret", str(caught.exception))
        for body, message in ((b"secret", "invalid JSON"), (b"[]", "unexpected response"),
                              (b'{"results":null}', "unexpected response")):
            with self.subTest(body=body), patch.object(providers.urllib.request, "urlopen", return_value=response(body)):
                with self.assertRaisesRegex(providers.ProviderError, message):
                    providers.search("openalex", "test", 1)

    def test_invalid_atom_and_size_limit(self):
        for body, message in ((b"<broken", "invalid XML"), (b"<html/>", "unexpected response"),
                              (b'<feed xmlns="http://www.w3.org/2005/Atom"><entry><id>http://arxiv.org/api/errors#bad</id></entry></feed>',
                               "API error")):
            with self.subTest(message=message), patch.object(providers, "_get", return_value=body):
                with self.assertRaisesRegex(providers.ProviderError, message):
                    providers.search("arxiv", "test", 1)
        with patch.object(providers, "MAX_RESPONSE_BYTES", 2), \
             patch.object(providers.urllib.request, "urlopen", return_value=response(b"123")):
            with self.assertRaisesRegex(providers.ProviderError, "size limit"):
                providers.search("crossref", "test", 1)


if __name__ == "__main__":
    unittest.main()
