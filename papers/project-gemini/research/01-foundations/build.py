"""Build with Python 3, PyMuPDF, and a TeX Live installation."""
from pathlib import Path
from subprocess import run
import fitz
import shutil
import zipfile

parts = [
 ('overview', 'Results and the shift-two deduction'),
 ('main', '3. Liouville at a shifted product'),
 ('eh', '1. Distribution in arithmetic progressions'),
 ('fourier', '4. Local Fourier uniformity'),
 ('twins', 'Twin primes and the missing divisor estimate')]
folder=Path("scratch/build")
folder.mkdir(parents=True,exist_ok=True)
merged=fitz.open()
toc=[]
for name,title in parts:
    for _ in range(2):
        run(['pdflatex','-interaction=nonstopmode','-halt-on-error',
             '-output-directory='+str(folder),name+'.tex'],check=True,
             stdout=(folder/(name+'.stdout')).open('w'))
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
                target.update(kind=fitz.LINK_GOTO,page=page+link['page'],to=fitz.Point(link['to'].x,doc[link['page']].rect.height-link['to'].y) if link['kind']==fitz.LINK_NAMED else link['to'])
            merged[page+srcpage.number].insert_link(target)
    if name!='overview':
        shutil.copyfile(src, ('bilinear' if name=='main' else name)+'.pdf')
for level,label,n in toc:
    if n>2 and level==1:
        for rect in merged[0].search_for('PDF pages '+str(n)):
            merged[0].insert_link({'kind':fitz.LINK_GOTO,'from':rect,'page':n-1,'to':fitz.Point(0,0)})
merged.set_toc(toc)
merged.set_metadata({'title':'Four conjectures and the gap to twin primes','subject':'Research notes and proof proposals'})
merged.save("wall-research.pdf",garbage=4,deflate=True)
check=fitz.open('wall-research.pdf')
print([(label,n) for lev,label,n in check.get_toc() if lev==1])
assert len(check)==31
assert all(len(p.get_text())>400 and '??' not in p.get_text() for p in check)
print('links',sum(len(p.get_links()) for p in check))
with zipfile.ZipFile('wall-source.zip','w',compression=zipfile.ZIP_DEFLATED) as z:
    for f in [name+'.tex' for name,_ in parts]+['analytic.tex','initial.tex','signed.tex','build.py']:
        z.write(f)
