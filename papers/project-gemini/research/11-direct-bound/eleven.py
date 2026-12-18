"""Run in this directory with Python, PyMuPDF and pdflatex."""
from pathlib import Path
from subprocess import run
import shutil, sys, zipfile, fitz
parts=[
    ('elevenguide', 'Guide and proof sketches'),
    ('elevenmain', 'A direct upper bound for the 100-factor sum'),
    ('ellptransfer', 'A divisor obstruction beyond the square root'),
    ('elchen', 'A limit of divisor tests with zero weight on primes'),
    ('ellpfour', 'A four-factor transfer at level 5/8'),
    ('elbar', 'How far can direct divisor bounds go?'),
    ('elmom', 'An exact reduction to pairs of composites'),
    ('elspec', 'A barrier for smooth divisor weights')]
checks=[name+'_check.py' for name,_ in parts[1:]]+['tenthanalytic_check.py']
if not __debug__:
    raise SystemExit("Enable Python assertions to run these checks.")
folder=Path("scratch/seq11")
folder.mkdir(parents=True,exist_ok=True)
merged=fitz.open()
toc=[]
for script in (checks if '--skipchecks' not in sys.argv else []):
    run([sys.executable,script],check=True)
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
    if name!='elevenguide':
        rects=merged[2].search_for(str(page+1)+'–'+str(page+len(doc)))
        assert len(rects)==1, (name, page+1, page+len(doc),rects)
        merged[2].insert_link({'kind':fitz.LINK_GOTO,'from':rects[0],'page':page,'to':fitz.Point(0,0)})
        shutil.copyfile(src, name+'.pdf')
merged.set_toc(toc)
merged.set_metadata({'title':'A direct bound for the 100-factor sum','subject':'Sieve estimates for primes and almost primes'})
merged.save("DirectBoundReport.pdf",garbage=4,deflate=True)
check=fitz.open('DirectBoundReport.pdf')
print([(label,n) for lev,label,n in check.get_toc() if lev==1])
assert len(check)==50
assert all(len(p.get_text())>400 and '??' not in p.get_text() for p in check)
assert sum(t["kind"]==fitz.LINK_GOTO for t in check[2].get_links())==len(parts)-1
assert all(0<=link['page']<len(check) for p in check for link in p.get_links() if link['kind']==fitz.LINK_GOTO)
print('links',sum(len(p.get_links()) for p in check))
for page in check:
    page.get_pixmap(matrix=fitz.Matrix(.25,.25))
shutil.copyfile(folder/'elevenguide.pdf','DirectBoundGuide.pdf')
with zipfile.ZipFile('DirectBoundReport.zip','w',compression=zipfile.ZIP_DEFLATED) as z:
    for f in [a+'.tex' for a,_ in parts]+['eleven.py','NOTES11.md',
            'ellptop.tex',
            'ellptop.raw',
            'ellptop_check.py',
            'elbartail.tex',
            'elbartail_check.py',
            'elmom.raw',
            'DirectBoundGuide.pdf','DirectBoundReport.pdf']+checks:
        z.write(f)
    for a,b in parts[1:]:
        z.write(folder/(a+'.pdf'),'articles/'+a+'.pdf')
with zipfile.ZipFile('DirectBoundReport.zip') as z:
    assert z.testzip() is None
