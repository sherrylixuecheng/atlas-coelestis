// A lightweight cold-load smoke test. It uses a preinstalled Chromium-family
// browser when available and skips explicitly when the environment has none.
const assert = require('node:assert/strict');
const {spawn, execFileSync} = require('node:child_process');
const {setTimeout: delay} = require('node:timers/promises');

function browserBinary() {
  const candidates = [process.env.BROWSER_BIN, 'chromium', 'chromium-browser', 'google-chrome', 'google-chrome-stable'].filter(Boolean);
  for (const candidate of candidates) {
    try { execFileSync(candidate, ['--version'], {stdio: 'ignore'}); return candidate; } catch (_) {}
  }
  return null;
}

(async () => {
  const browser = browserBinary();
  if (!browser) {
    console.log('Browser smoke skipped: no Chromium-family executable (set BROWSER_BIN to enable).');
    return;
  }
  const port = 8731 + Math.floor(Math.random() * 500);
  const server = spawn('python3', ['scripts/serve_site.py', '--port', String(port)], {stdio: ['ignore', 'pipe', 'pipe']});
  let browserProcess;
  try {
    await new Promise((resolve, reject) => {
      const timer = setTimeout(() => reject(new Error('site server did not start')), 5000);
      server.stdout.once('data', () => { clearTimeout(timer); resolve(); });
      server.once('error', reject);
    });
    const url = `http://127.0.0.1:${port}/?lang=en&star=AN-02`;
    const args = ['--headless', '--disable-gpu', '--no-sandbox', '--disable-dev-shm-usage', '--virtual-time-budget=5000', '--dump-dom', url];
    browserProcess = spawn(browser, args, {stdio: ['ignore', 'pipe', 'pipe']});
    let stdout = '', stderr = '';
    browserProcess.stdout.on('data', chunk => { stdout += chunk; });
    browserProcess.stderr.on('data', chunk => { stderr += chunk; });
    const code = await new Promise(resolve => browserProcess.once('close', resolve));
    assert.equal(code, 0, `browser exited with ${code}: ${stderr}`);
    assert.match(stdout, /<title>Atlas Coelestis<\/title>/);
    assert.match(stdout, /id="sky"/);
    const browserErrors = stderr.split('\n').filter(line => /\b(?:SEVERE|Uncaught|ERR_ABORTED|Failed to load resource)\b/i.test(line));
    assert.deepEqual(browserErrors, [], `browser console/resource errors:\n${browserErrors.join('\n')}`);
    console.log(`Browser smoke passed with ${browser}`);
  } finally {
    if (browserProcess && !browserProcess.killed) browserProcess.kill('SIGTERM');
    server.kill('SIGTERM');
    await delay(50);
  }
})().catch(error => { console.error(error.stack || error); process.exitCode = 1; });
