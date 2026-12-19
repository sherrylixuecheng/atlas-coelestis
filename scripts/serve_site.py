"""Serve the checked-in Atlas on loopback, including cold browser loads."""
import argparse
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

SITE = Path(__file__).resolve().parents[1] / "site"


class PreviewServer(ThreadingHTTPServer):
    # Parallel scripts and styles can overflow Python 3.11's five pending connections.
    request_queue_size = 64


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--port", type=int, default=8731)
    args = parser.parse_args()
    handler = partial(SimpleHTTPRequestHandler, directory=str(SITE))
    with PreviewServer(("127.0.0.1", args.port), handler) as server:
        print(f"http://127.0.0.1:{server.server_port}/", flush=True)
        try:
            server.serve_forever()
        except KeyboardInterrupt:
            pass
