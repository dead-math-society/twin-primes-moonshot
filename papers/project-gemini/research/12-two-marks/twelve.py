"""Run in this directory with Python, PyMuPDF and pdflatex."""
from pathlib import Path
from subprocess import run
import shutil, sys, zipfile, fitz
parts=[
    ('twguide', 'Guide and proof sketches'),
    ('twbal', 'Sharper direct bounds with two marked primes'),
    ('twlow', 'A lower sieve with two marked primes'),
    ('twlowplus', 'Higher levels for the first marked prime'),
    ('twmarks', 'Five sifting limits and two marked prime factors'),
    ('twpar', 'Choosing the modulus groups at each marked prime'),
    ('twsel', 'A Selberg square on the composite correction'),
    ('twselmore', 'Two marks with a weighted semiprime successor'),
    ('twlev', 'Two marked primes and a lower distribution threshold'),
    ('twpair', 'A limit for squares on pairs of composites')]
checks=[name+'_check.py' for name,_ in parts[1:]]
if not __debug__:
    raise SystemExit("Enable Python assertions to run these checks.")
folder=Path("scratch/seq12")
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
    if name!='twguide':
        rects=merged[2].search_for(str(page+1)+'–'+str(page+len(doc)))
        assert len(rects)==1, (name, page+1, page+len(doc),rects)
        merged[2].insert_link({'kind':fitz.LINK_GOTO,'from':rects[0],'page':page,'to':fitz.Point(0,0)})
        shutil.copyfile(src, name+'.pdf')
merged.set_toc(toc)
merged.set_metadata({'title':'Sharper direct bounds with two marked primes','subject':'Sieve estimates for primes and almost primes'})
merged.save("TwoMarksReport.pdf",garbage=4,deflate=True)
check=fitz.open('TwoMarksReport.pdf')
print([(label,n) for lev,label,n in check.get_toc() if lev==1])
assert len(check)==48
assert all(len(p.get_text())>400 and '??' not in p.get_text() for p in check)
assert sum(t["kind"]==fitz.LINK_GOTO for t in check[2].get_links())==len(parts)-1
assert all(0<=link['page']<len(check) for p in check for link in p.get_links() if link['kind']==fitz.LINK_GOTO)
print('links',sum(len(p.get_links()) for p in check))
for page in check:
    page.get_pixmap(matrix=fitz.Matrix(.25,.25))
shutil.copyfile(folder/'twguide.pdf','TwoMarksGuide.pdf')
with zipfile.ZipFile('TwoMarksReport.zip','w',compression=zipfile.ZIP_DEFLATED) as z:
    for f in [a+'.tex' for a,_ in parts]+['twelve.py','NOTES12.md',
            'twbal.raw','twbal_check.cpp','twpar.raw','twsel.raw',
            'twsel_check.cpp','twselmore.raw','twselgain_check.py',
            'TwoMarksGuide.pdf','TwoMarksReport.pdf']+checks:
        z.write(f)
    for a,b in parts[1:]:
        z.write(folder/(a+'.pdf'),'articles/'+a+'.pdf')
with zipfile.ZipFile('TwoMarksReport.zip') as z:
    assert z.testzip() is None
