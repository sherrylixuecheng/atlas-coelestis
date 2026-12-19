"""Bounded, read-only bibliographic searches and OpenAlex citation lookups.

Each search requests one page of at most MAX_LIMIT records. References require
one work lookup and, when nonempty, one batch lookup. Provider errors never
include request URLs, response bodies or credentials.
"""

import http.client
import json
import os
import re
import time
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET


MAX_LIMIT = 100
TIMEOUT = 15
MAX_RESPONSE_BYTES = 8 * 1024 * 1024
_USER_AGENT = "AtlasCoelestis-Literature/1.0"
_ATOM = "{http://www.w3.org/2005/Atom}"
_ARXIV = "{http://arxiv.org/schemas/atom}"
_ARXIV_ID = re.compile(r"(?:\d{4}\.\d{4,5}|[a-zA-Z][a-zA-Z.-]*/\d{7})(?:v\d+)?")
_OPENALEX_ID = re.compile(r"(?:https?://(?:api\.)?openalex\.org/(?:works/)?)?(W\d+)", re.I)
_last_arxiv_request = None


class ProviderError(RuntimeError):
    """An upstream request failed or returned an unexpected response."""


def _limit(limit):
    if isinstance(limit, bool) or not isinstance(limit, int) or not 1 <= limit <= MAX_LIMIT:
        raise ValueError(f"limit must be an integer from 1 to {MAX_LIMIT}")


def _url(base, params):
    return base + "?" + urllib.parse.urlencode(params)


def _get(url, provider):
    global _last_arxiv_request
    # arXiv asks automated clients to make at most one request every three seconds.
    if provider == "arxiv":
        if _last_arxiv_request is not None:
            delay = 3 - (time.monotonic() - _last_arxiv_request)
            if delay > 0:
                time.sleep(delay)
        _last_arxiv_request = time.monotonic()
    request = urllib.request.Request(url, headers={"User-Agent": _USER_AGENT})
    if provider == "openalex":
        key = os.environ.get("OPENALEX_API_KEY")
        if key:
            # Do not forward the credential if urllib follows a redirect.
            request.add_unredirected_header("Authorization", "Bearer " + key)
    try:
        with urllib.request.urlopen(request, timeout=TIMEOUT) as response:
            body = response.read(MAX_RESPONSE_BYTES + 1)
    except urllib.error.HTTPError as exc:
        raise ProviderError(f"{provider}: HTTP {exc.code}") from None
    except (urllib.error.URLError, OSError, http.client.HTTPException, ValueError):
        raise ProviderError(f"{provider}: network request failed") from None
    if len(body) > MAX_RESPONSE_BYTES:
        raise ProviderError(f"{provider}: response exceeds size limit")
    return body


def _json(url, provider):
    try:
        result = json.loads(_get(url, provider))
    except (UnicodeError, json.JSONDecodeError):
        raise ProviderError(f"{provider}: invalid JSON response") from None
    if not isinstance(result, dict):
        raise ProviderError(f"{provider}: unexpected response structure")
    return result


def _text(value):
    return " ".join(value.split()) if isinstance(value, str) else ""


def normalize_doi(value):
    """Return a bare lowercase DOI, or None for a non-DOI value."""
    value = _text(value)
    value = re.sub(r"^(?:https?://(?:dx\.)?doi\.org/|doi:\s*)", "", value, flags=re.I)
    return value.lower() if re.fullmatch(r"10\.\d{4,9}/\S+", value) else None


def normalize_arxiv(value):
    """Return a bare arXiv identifier, preserving any version suffix."""
    value = _text(value)
    if re.match(r"^(?:https?://(?:dx\.)?doi\.org/|doi:)", value, re.I):
        value = normalize_doi(value) or ""
    value = re.sub(r"^(?:https?://(?:www\.)?arxiv\.org/(?:abs|pdf)/|arxiv:|10\.48550/arxiv\.)", "", value, flags=re.I)
    if value.lower().endswith(".pdf"):
        value = value[:-4]
    return value if _ARXIV_ID.fullmatch(value) else None


def normalize_openalex(value):
    """Return a bare uppercase OpenAlex work ID, or None."""
    match = _OPENALEX_ID.fullmatch(_text(value))
    return match.group(1).upper() if match else None


def _year(value):
    return value if isinstance(value, int) and not isinstance(value, bool) else None


def _record(provider, title, doi=None, arxiv=None, openalex=None, year=None, authors=None, url=None, **extra):
    title = _text(title)
    if not title:
        raise ProviderError(f"{provider}: record missing title")
    return {
        "provider": provider, "title": title, "doi": doi, "arxiv": arxiv,
        "openalex": openalex, "year": year, "authors": authors or [],
        "url": _text(url) or None, **extra,
    }


def _crossref(item):
    if not isinstance(item, dict):
        raise ProviderError("crossref: unexpected record structure")
    titles = item.get("title") or []
    title = titles[0] if isinstance(titles, list) and titles else ""
    authors = []
    for author in item.get("author") or []:
        if isinstance(author, dict):
            name = _text(" ".join(_text(author.get(k)) for k in ("given", "family")))
            name = name or _text(author.get("name"))
            if name:
                authors.append(name)
    year = None
    for field in ("published", "published-print", "published-online", "issued"):
        date = item.get(field) or {}
        parts = date.get("date-parts") if isinstance(date, dict) else None
        if isinstance(parts, list) and parts and isinstance(parts[0], list) and parts[0]:
            year = _year(parts[0][0])
            if year is not None:
                break
    doi = normalize_doi(item.get("DOI"))
    return _record("crossref", title, doi=doi, arxiv=normalize_arxiv(doi),
                   year=year, authors=authors, url=item.get("URL") or (f"https://doi.org/{doi}" if doi else None),
                   **({"publication_type": item["type"]} if _text(item.get("type")) else {}))


def _openalex(item):
    if not isinstance(item, dict):
        raise ProviderError("openalex: unexpected record structure")
    authors = []
    for authorship in item.get("authorships") or []:
        if isinstance(authorship, dict):
            author = authorship.get("author") or {}
            if isinstance(author, dict) and _text(author.get("display_name")):
                authors.append(_text(author["display_name"]))
    doi = normalize_doi(item.get("doi"))
    arxiv = normalize_arxiv(doi)
    for location in item.get("locations") or []:
        if isinstance(location, dict) and not arxiv:
            arxiv = normalize_arxiv(location.get("landing_page_url"))
    ident = normalize_openalex(item.get("id"))
    if not ident:
        raise ProviderError("openalex: record missing valid work identifier")
    primary = item.get("primary_location") or {}
    landing = primary.get("landing_page_url") if isinstance(primary, dict) else None
    extra = {}
    if _text(item.get("type")):
        extra["publication_type"] = item["type"]
    if isinstance(item.get("is_retracted"), bool):
        extra["is_retracted"] = item["is_retracted"]
    return _record("openalex", item.get("display_name") or item.get("title"), doi=doi,
                   arxiv=arxiv, openalex=ident, year=_year(item.get("publication_year")),
                   authors=authors, url=landing or (f"https://doi.org/{doi}" if doi else None)
                   or (f"https://openalex.org/{ident}" if ident else None), **extra)


def _openalex_results(url, limit):
    payload = _json(url, "openalex")
    items = payload.get("results")
    if not isinstance(items, list):
        raise ProviderError("openalex: unexpected response structure")
    return [_openalex(item) for item in items[:limit]]


def _arxiv_results(url, limit):
    try:
        root = ET.fromstring(_get(url, "arxiv"))
    except ET.ParseError:
        raise ProviderError("arxiv: invalid XML response") from None
    if root.tag != _ATOM + "feed":
        raise ProviderError("arxiv: unexpected response structure")
    result = []
    for entry in root.findall(_ATOM + "entry")[:limit]:
        ident_url = _text(entry.findtext(_ATOM + "id"))
        ident = normalize_arxiv(ident_url)
        if not ident:
            # arXiv also returns API errors as Atom entries.
            raise ProviderError("arxiv: API error or invalid record identifier")
        published = _text(entry.findtext(_ATOM + "published"))
        year = int(published[:4]) if re.match(r"^\d{4}-", published) else None
        authors = [_text(a.findtext(_ATOM + "name")) for a in entry.findall(_ATOM + "author")]
        result.append(_record("arxiv", entry.findtext(_ATOM + "title"),
                              doi=normalize_doi(entry.findtext(_ARXIV + "doi")), arxiv=ident, year=year,
                              authors=[name for name in authors if name],
                              url=f"https://arxiv.org/abs/{ident}"))
    return result


def search(provider, query, limit):
    """Search one page. arXiv accepts its native query syntax or plain text."""
    _limit(limit)
    if provider not in ("crossref", "openalex", "arxiv"):
        raise ValueError("provider must be crossref, openalex or arxiv")
    if not isinstance(query, str) or not query.strip():
        raise ValueError("query must be a nonempty string")
    query = query.strip()
    if provider == "crossref":
        payload = _json(_url("https://api.crossref.org/works", {"query.bibliographic": query, "rows": limit}), provider)
        message = payload.get("message")
        items = message.get("items") if isinstance(message, dict) else None
        if not isinstance(items, list):
            raise ProviderError("crossref: unexpected response structure")
        return [_crossref(item) for item in items[:limit]]
    if provider == "openalex":
        return _openalex_results(_url("https://api.openalex.org/works", {"search": query, "per_page": limit}), limit)
    # A fielded query is passed through. Plain words are searched across all fields.
    if not re.search(r"(?:^|[\s(])(?:ti|au|abs|co|jr|cat|rn|id|all|submittedDate):", query):
        query = f"all:({query})"
    return _arxiv_results(_url("https://export.arxiv.org/api/query",
                               {"search_query": query, "start": 0, "max_results": limit}), limit)


def citations(openalex_id, relation, limit):
    """Return one page of works referenced by, or citing, an OpenAlex work."""
    _limit(limit)
    ident = normalize_openalex(openalex_id)
    if not ident:
        raise ValueError("openalex_id must be a W identifier or OpenAlex work URL")
    if relation not in ("references", "cited_by"):
        raise ValueError("relation must be references or cited_by")
    base = "https://api.openalex.org/works"
    if relation == "cited_by":
        return _openalex_results(_url(base, {"filter": f"cites:{ident}", "per_page": limit}), limit)
    work = _json(f"{base}/{ident}", "openalex")
    if normalize_openalex(work.get("id")) != ident:
        raise ProviderError("openalex: work identifier missing or mismatched")
    refs = work.get("referenced_works")
    if not isinstance(refs, list):
        raise ProviderError("openalex: unexpected references structure")
    ids = []
    for ref in refs:
        ref_id = normalize_openalex(ref)
        if not ref_id:
            raise ProviderError("openalex: invalid reference identifier")
        if ref_id not in ids:
            ids.append(ref_id)
        if len(ids) == limit:
            break
    if not ids:
        return []
    results = _openalex_results(_url(base, {"filter": "openalex:" + "|".join(ids), "per_page": len(ids)}), len(ids))
    by_id = {item["openalex"]: item for item in results}
    if any(ref not in by_id for ref in ids):
        raise ProviderError("openalex: referenced work missing from batch response")
    return [by_id[ref] for ref in ids]
