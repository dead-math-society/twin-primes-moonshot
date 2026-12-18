"""Run in this directory with Python, PyMuPDF and pdflatex."""
from pathlib import Path
from subprocess import run
import shutil, sys, zipfile, fitz
from concurrent.futures import ThreadPoolExecutor
parts=[
    ('thguide', 'Guide and proof sketches'),
    ('thbuch', 'Sifting a second time on a marked cofactor'),
    ('thlow', 'Successive increases in the level and a third marked prime'),
    ('thmark', 'Three marked prime factors of the predecessor'),
    ('thtri', 'Two successive least primes on the predecessor'),
    ('thnew', 'An unweighted sign test at distance two'),
    ('thlev', 'A third mark and a smaller progression hypothesis'),
    ('thdual', 'An obstruction for the semiprime weight')]
checks=[name+'_check.py' for name,_ in parts[1:]]
if not __debug__:
    raise SystemExit("Enable Python assertions to run these checks.")
folder=Path("scratch/seq13")
folder.mkdir(parents=True,exist_ok=True)
merged=fitz.open()
toc=[]
def verify(script):
    run([sys.executable,script],check=True)

if '--skipchecks' not in sys.argv:
    with ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(verify, sorted(checks, key=lambda f: f not in ('thmark_check.py', 'thtri_check.py'))))
for name,title in parts:
    if '--reuse' not in sys.argv or not (folder/(name+'.pdf')).exists():
        for _ in range(3):
            with (folder/(name+'.stdout')).open('w') as out:
                run(['pdflatex','-interaction=nonstopmode','-halt-on-error',
                     '-output-directory='+str(folder),name+'.tex'],check=True,stdout=out)
    log=(folder/(name+'.log')).read_text(errors='replace')
    assert 'Overfull' not in log and 'undefined references' not in log
    src=folder/(name+'.pdf')
    doc=fitz.open(src)
    page=len(merged)
    toc.append([1,title,page+1])
    toc.extend([[lev+1,label,page+p] for lev,label,p in doc.get_toc()])
    merged.insert_pdf(doc,links=False)
    for srcpage in doc:
        for link in srcpage.get_links():
            target={'from':link['from']}
            if link['kind']==fitz.LINK_URI:
                target.update(kind=fitz.LINK_URI,uri=link['uri'])
            else:
                assert 0<=link['page']<len(doc)
                point=link['to']
                if link['kind']==fitz.LINK_NAMED:
                    point=fitz.Point(point.x,doc[link['page']].rect.height-point.y)
                target.update(kind=fitz.LINK_GOTO,page=page+link['page'],to=point)
            merged[page+srcpage.number].insert_link(target)
    if name!='thguide':
        rects=merged[2].search_for(str(page+1)+'–'+str(page+len(doc)))
        assert len(rects)==1, (name, page+1, page+len(doc),rects)
        merged[2].insert_link({'kind':fitz.LINK_GOTO,'from':rects[0],'page':page,'to':fitz.Point(0,0)})
        shutil.copyfile(src, name+'.pdf')
merged.set_toc(toc)
merged.set_metadata({'title':'Three marked primes and a sign test','subject':'Sieve estimates for primes and almost primes'})
merged.save("ThreeMarksReport.pdf",garbage=4,deflate=True)
check=fitz.open('ThreeMarksReport.pdf')
print([(label,n) for lev,label,n in check.get_toc() if lev==1])
assert len(check)==43
assert all(len(p.get_text())>400 and '??' not in p.get_text() for p in check)
assert sum(t["kind"]==fitz.LINK_GOTO for t in check[2].get_links())==len(parts)-1
assert all(0<=link['page']<len(check) for p in check for link in p.get_links() if link['kind']==fitz.LINK_GOTO)
print('links',sum(len(p.get_links()) for p in check))
for page in check:
    page.get_pixmap(matrix=fitz.Matrix(.25,.25))
shutil.copyfile(folder/'thguide.pdf','ThreeMarksGuide.pdf')
with zipfile.ZipFile('ThreeMarksReport.zip','w',compression=zipfile.ZIP_DEFLATED) as z:
    for f in [a+'.tex' for a,_ in parts]+['thirteen.py','NOTES13.md',
            'thbuch.raw','thlow.raw','thtri.raw','thtri_pair.raw',
            'thbuch_check.cpp','thlow_check.cpp','thmark_check.cpp',
            'thtri_check.cpp','thlev_check.cpp','thnew_check.cpp',
            'twbal.raw','twpar.raw','twselmore.raw','twbal_check.py',
            'twbal_check.cpp','twmarks_check.py','twpar_check.py',
            'ThreeMarksGuide.pdf','ThreeMarksReport.pdf']+checks:
        z.write(f)
    for a,b in parts[1:]:
        z.write(folder/(a+'.pdf'),'articles/'+a+'.pdf')
with zipfile.ZipFile('ThreeMarksReport.zip') as z:
    assert z.testzip() is None
