"""Run in the directory with the source files. Needs pdflatex and PyMuPDF."""
from pathlib import Path
from subprocess import run
import shutil
import sys
import zipfile
import fitz

parts = [
 ('guide', 'First results, reading guide and scope'),
 ('loworder', 'Two and three prime factors'),
 ('targets', 'A compact frequency test for twin primes'),
 ('moments', 'Positive moments of composite shifts'),
 ('signed2', 'A reduction to two rough factors'),
 ('crossing', 'Crossing the square root with Möbius weights'),
 ('signedblocks', 'Signed progression errors'),
 ('graph2', 'Eight small prime factors and a prime cofactor'),
 ('coverage', 'Explicit bounds at fixed factor counts'),
 ('multipliers', 'Prime pairs with a small multiplier'),
 ('generating', 'Almost-prime neighbours of primes'),
 ('bands', 'Parity at shifted products of primes'),
 ('fourier2', 'Growing families of moving frequencies'),
 ('obstruction', 'A limitation of bilinear and two-point tests')]
folder=Path("scratch/second")
folder.mkdir(parents=True,exist_ok=True)
merged=fitz.open()
toc=[]
for script in ('loworder_check.py','mass_check.py'):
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
    if name!='guide':
        rects=merged[1].search_for('PDF pages '+str(page+1)+'–'+str(page+len(doc)))
        assert len(rects)==1, (name, page+1, page+len(doc),rects)
        merged[1].insert_link({'kind':fitz.LINK_GOTO,'from':rects[0],'page':page,'to':fitz.Point(0,0)})
        shutil.copyfile(src, name+'.pdf')
merged.set_toc(toc)
merged.set_metadata({'title':'Composite neighbours of primes','subject':'Research drafts on the four conjectures and twin primes'})
merged.save("wall-followup.pdf",garbage=4,deflate=True)
check=fitz.open('wall-followup.pdf')
print([(label,n) for lev,label,n in check.get_toc() if lev==1])
assert len(check)==75
assert all(len(p.get_text())>400 and '??' not in p.get_text() for p in check)
assert len(check[1].get_links())==len(parts)-1
assert all(0<=link['page']<len(check) for p in check for link in p.get_links() if link['kind']==fitz.LINK_GOTO)
print('links',sum(len(p.get_links()) for p in check))
with zipfile.ZipFile('wall-followup-source.zip','w',compression=zipfile.ZIP_DEFLATED) as z:
    for f in [name+'.tex' for name,_ in parts]+['second.py','loworder_check.py','mass_check.py','README.md']:
        z.write(f)
    for name in ['main.tex','analytic.tex','initial.tex','eh.tex']:
        src=Path('first')/name
        z.write(src if src.exists() else name,'first/'+name)

