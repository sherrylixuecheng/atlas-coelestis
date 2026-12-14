# Security Policy · 安全政策

## Supported Scope

- **Interactive web atlas (`site/`)**: Static client-side HTML/CSS/JS with no user accounts or server-side database. Reading notes, favourites, and history are stored locally in the visitor’s browser `localStorage`.
- **Lean 4 formalization & build (`Coelestis/`, `vendor/`)**: Uses `lake comparator` (sandboxed with `bubblewrap` on Linux in CI) to ensure solution proofs cannot tamper with statement checks or introduce hidden axioms.

## Reporting a Vulnerability

If you discover a security issue—for example:
- Cross-site scripting (XSS) or unsafe handling of URL parameters / imported notes in `site/`;
- A way to bypass `lake comparator` checks, axiom restrictions, or CI verification scripts;
- Accidental inclusion of secrets or sensitive files;

please **do not** disclose it in a public issue before it is addressed. Instead:
1. Use **GitHub Private Vulnerability Reporting** (Security → Advisories → Report a vulnerability) if enabled on the repository, or
2. Contact the maintainer privately via the maintainer email recorded in the repository’s git history (`lcheng2@caltech.edu`).

Please include steps to reproduce and the affected file(s) or script(s). We will acknowledge receipt and work on a fix promptly.
