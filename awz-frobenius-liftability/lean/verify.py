"""Check the published source fingerprints and external-admission attribution."""
from pathlib import Path
import hashlib,json,re
root=Path(__file__).resolve().parent
record=json.loads((root/'source-validation.json').read_text(encoding='utf-8'))
assert record['entry_point_checks_complete'], 'The staged entry-point checks have not completed.'
for row in record['modules']:
    assert hashlib.sha256((root/row['file']).read_bytes()).hexdigest()==row['sha256'], row['file']
assert {p.name for p in root.glob('*.lean')}=={r['file'] for r in record['modules']}
refs=json.loads((root/'external-references.json').read_text(encoding='utf-8'))['references']
allowed={r['declaration'] for r in refs}
external_files={r.get('file','ExternalCanonicalLifting.lean') for r in refs}
for p in root.glob('*.lean'):
    if p.name not in external_files:
        assert not re.search(r'^\s*sorry\s*$',p.read_text(encoding='utf-8-sig'),re.M),p.name
census=json.loads((root/'axiom-census.json').read_text(encoding='utf-8'))
for r in census['declarations']:
    assert set(r['axioms'])<={'propext','Classical.choice','Quot.sound','sorryAx'},r['declaration']
    assert set(r['admitted_external_references'])<=allowed,r['declaration']
    assert 'sorryAx' not in r['axioms'] or r['admitted_external_references'],r['declaration']
assert census['main_theorem_a_formalized'] and census['main_theorem_b_formalized']
print(f"Verified {len(record['modules'])} local source fingerprints and {len(census['declarations'])} audited declarations; {len(allowed)} listed external admissions. Scope: main theorems A/B only.")
