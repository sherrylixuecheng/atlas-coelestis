"""Join a local conditional-claim review to deferred helpers. No Lean or graph writes."""
import argparse
import csv
import json
from collections import defaultdict
from pathlib import Path
import re
import tomllib

OUT = Path('build/science-review/premises')
# Shared work packages only. Preserve each claim's stronger or additional conditions.
PACKAGES = {
    'C³ eigenbranch and normalization': 'RS-10.5 RS-10.6 RS-10.7 RS-10.8 RS-10.9',
    'Smooth constrained energy at the chosen particle number': 'CB-06.1 CB-17.4 CB-17.5',
    'Crystal-field gap and level order': 'IC-06.2 IC-06.3 IC-06.4',
    'Moment bounds and finite seeds': 'CD-34.1 CD-34.2',
    'Spectral isolation and dilation derivatives': 'BS-26.9 BS-26.11 BS-26.12 BS-26.13',
    'LJ8 exclusion, attainment and local certificates': 'MD-10.1 MD-10.2 MD-10.4 MD-10.5',
    'Contact displacement and two-body reduction': 'EA-42.1 EA-42.2',
    'Second-order potential and coefficient matching': 'DF-19.1 DF-19.2',
}
DECL = re.compile(r"(?m)^[ \t]*(?:@\[[^\n]*?\]\s*)?(?:(?:noncomputable|public|protected|private)\s+)*(?:lemma|theorem|def|abbrev|structure|instance)\s+([\w'.₀-₉]+)")


def read(path):
    with open(path, encoding='utf-8-sig') as f:
        return list(csv.DictReader(f))


def save(name, header, rows):
    with (OUT / name).open('w', encoding='utf-8-sig', newline='') as f:
        writer = csv.writer(f)
        writer.writerow(header)
        writer.writerows(rows)


def locate(path, lean):
    """Return a lexical excerpt, not a dependency or equivalence judgement."""
    if not path.is_file():
        return '', '', ''
    text = path.read_text()
    name = lean.split('.')[-1]
    matches = list(DECL.finditer(text))
    hits = [i for i, m in enumerate(matches) if m[1].split('.')[-1] == name]
    if len(hits) != 1:
        return '', '', ''
    i = hits[0]
    m = matches[i]
    body = text[m.end():matches[i+1].start() if i+1 < len(matches) else None]
    names = set(re.findall(r"[\w']+", re.sub(r'/\-.*?\-/|--[^\n]*', '', body, flags=re.S)))
    return f'{path}#L{text.count(chr(10), 0, m.start())+1}', names, m[0].strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('checklist')
    parser.add_argument('candidates')
    args = parser.parse_args()
    claims = read(args.checklist)
    helpers = [r for r in read(args.candidates) if r['status'] == '暂缓']
    live = {p['id']: p['lean'] for f in Path('catalog').glob('[0-9]*.toml')
            for t in tomllib.loads(f.read_text())['theory']
            for p in t.get('propositions', []) if not p.get('retired')}
    if not claims or not helpers or len({r['编号'] for r in claims}) != len(claims):
        raise ValueError('Empty input or duplicate target')
    packages = {k: name for name, ids in PACKAGES.items() for k in ids.split()}
    grouped = defaultdict(list)
    index = {}
    for row in claims:
        k, name = row['编号'], row['Lean 声明']
        if live.get(k) != name:
            raise ValueError(f'Catalogue binding changed for {k}')
        path = Path(row['目标声明位置'].split('#')[0])
        loc, words, _ = locate(path, name)
        index[k] = path, name.split('.')[-1], loc, words
        if row['前提判断'][0] in 'GB':
            grouped[packages.get(k, k)].append(row)
    replacements = {
        'square_saw_scaling_of_log_ratio_summable': 'PS-128.2 中 hrem 直接给出部分和收敛',
        'oneHole_spin_hop_uniform': 'oneHoleSpinHop 与常函数复合，按定义化简',
        'schumacher_coding_achievability': '见 schumacher_coding_achievable_limit，需从收敛推出阈值结论',
    }
    matches = []
    for r in helpers:
        path = Path('Coelestis') / (r['module'].replace('.', '/') + '.lean')
        short = r['lean'].split('.')[-1]
        loc, words, decl = locate(path, r['lean'])
        leads = []
        for k, (src, name, _, body) in index.items():
            if short in body:
                leads.append(k + ' 目标提及辅助项')
            elif name in words:
                leads.append(k + ' 辅助项提及目标')
            elif src == path:
                leads.append(k + ' 同文件')
        matches.append([r['lean'], loc or '原名未定位', decl or replacements.get(short, '需复核'), ' / '.join(leads) or '未检出直接线索', r['reason']])
    OUT.mkdir(parents=True, exist_ok=True)
    save('helpers.csv', ['辅助声明','当前位置','当前声明','词法线索（需核对）','原暂缓理由'], matches)
    save('work.csv', ['复核任务','目标','分项范围','逐项缺口','声明位置'], (
        [key, ' '.join(r['编号'] for r in group),
         ' / '.join(r['编号']+' '+r['前提判断'] for r in group),
         '\n'.join(r['编号']+' '+r['仍需解决'] for r in group),
         '\n'.join(index[r['编号']][2] or '待重新定位' for r in group)]
        for key,group in sorted(grouped.items(), key=lambda item: -len(item[1]))))
    save('locations.csv', ['编号','原位置','当前声明位置','相容性','复核要点'], (
        [r['编号'],r['目标声明位置'], index[r['编号']][2] or '待重新定位',r['相容性'],r['相容性依据或核验建议']]
        for r in claims))
    source = Path('site/js/kg-premises.js').read_text()
    notes = json.loads(source.split('window.KG.premises = ', 1)[1].strip().removesuffix(';'))
    by_target = defaultdict(list)
    for note in notes:
        for k in note['targets']:
            by_target[k].append(note)
    save('ledger.csv', ['编号','前提分类','相容性','关键输入（前轮）','已查明的范围','未解决','候选来源','当前声明位置','图谱注解类型','图谱依据','图谱范围'], (
        [r['编号'], r['前提判断'], r['相容性'], r['关键输入（据前轮底稿，须对照声明）'],
         r['库内结果及适用范围'], r['仍需解决'], r['相关来源或候选'], index[r['编号']][2],
         note.get('kind','未选录'), ' '.join(note.get('evidence',[])), note.get('zh','')]
        for r in claims for note in by_target.get(r['编号'], [{}])))
    print(len(index), 'claims,', len(helpers), 'helpers,', len(grouped), 'work packages')
    print('Unresolved locations:', [k for k, v in index.items() if not v[2]],
          [r[0] for r in matches if r[1] == '原名未定位'])


if __name__ == '__main__':
    main()
