# Security Policy · 安全政策

[中文](#chinese) · [English](#supported-scope)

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

<a id="chinese"></a>

## 安全政策

### 适用范围

- **交互星图（`site/`）** 使用静态 HTML、CSS 和 JavaScript，没有用户账户或服务端数据库。阅读手记、收藏和历史记录存放在访问者浏览器的 `localStorage` 中。
- **Lean 4 形式化与构建（`Coelestis/`、`vendor/`）** 使用 `lake comparator` 检查证明，防止证明代码干扰陈述核查或引入隐藏公理。Linux CI 中的沙箱比较任务使用 `bubblewrap`。

### 私下报告漏洞

如果你发现星图存在跨站脚本（XSS）问题、网址参数或导入手记处理不安全、比较器或公理限制及 CI 验证可以被绕过，或仓库误收了密钥和敏感文件，请在问题修复前**不要通过公开议题披露细节**。可以选择以下任一途径。

1. 如仓库已启用 GitHub 私密漏洞报告，请进入 **Security → Advisories → Report a vulnerability**。
2. 使用 Git 历史中记录的维护者邮箱（`lcheng2@caltech.edu`）私下联系。

请说明复现步骤和受影响的文件或脚本。我们会确认收到报告，并尽快着手修复。
