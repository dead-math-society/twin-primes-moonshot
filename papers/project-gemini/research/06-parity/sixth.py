"""Run in this directory with Python, PyMuPDF and pdflatex."""
from pathlib import Path
from subprocess import run
import shutil, sys, zipfile, fitz
parts=[
('sixthguide','Guide and proof sketches'),
('sixthmain','The new error bound'),
('sixthunion','The union of signed intervals'),
('sixthoptimal','Position in the Fourier integral'),
('sixthscale','A sign test over scales and a stronger Chen bound'),
('sixthtransfer','A column of signed moments'),
('sixthsparse','Sparse reconstruction by interpolation'),
('sixthsieve','A bound on the semiprime term'),
('sixthshape','A conditional estimate using near-full moduli'),
('sixthhardy','Gaussian bounds and sampling on one side'),
('sixthgauss','Comparison sets at both Gaussian endpoints')]
checks=['seventhwalk.py','sixthmain_check.py','sixthunion_check.py','sixthoptimal_check.py','sixthscale_check.py','sixthsieve_check.py','sixthshape_check.py','fourthsieve.py']
folder=Path("scratch/sixth")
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
    if name!='sixthguide':
        rects=merged[2].search_for(str(page+1)+'–'+str(page+len(doc)))
        assert len(rects)==1, (name, page+1, page+len(doc),rects)
        merged[2].insert_link({'kind':fitz.LINK_GOTO,'from':rects[0],'page':page,'to':fitz.Point(0,0)})
        if name.startswith('sixth') or not Path(name+'.pdf').exists(): shutil.copyfile(src, name+'.pdf')
merged.set_toc(toc)
merged.set_metadata({'title':'The 100-factor test and the parity barrier','subject':'Fourier energy, signed moments and correlations over scales'})
merged.save("ParityReport.pdf",garbage=4,deflate=True)
check=fitz.open('ParityReport.pdf')
print([(label,n) for lev,label,n in check.get_toc() if lev==1])
assert len(check)==60
assert all(len(p.get_text())>400 and '??' not in p.get_text() for p in check)
assert sum(t["kind"]==fitz.LINK_GOTO for t in check[2].get_links())==len(parts)-1
assert all(0<=link['page']<len(check) for p in check for link in p.get_links() if link['kind']==fitz.LINK_GOTO)
print('links',sum(len(p.get_links()) for p in check))
for page in check:
    page.get_pixmap(matrix=fitz.Matrix(.25,.25))
shutil.copyfile(folder/'sixthguide.pdf','ParityGuide.pdf')
with zipfile.ZipFile('ParityReport.zip','w',compression=zipfile.ZIP_DEFLATED) as z:
    for f in [a+'.tex' for a,_ in parts]+['sixth.py','seventhwalk.tex','sixthunion_pos.cpp','sixthoptimal_check.cpp','sixthunion_check.cpp','NOTES6.md','ParityGuide.pdf','ParityReport.pdf']+checks:
        z.write(f)
    for a,b in parts[1:]:
        z.write(folder/(a+'.pdf'),'articles/'+a+'.pdf')
    for f in ['SequenceReport.pdf','fourthsieve.pdf','fourthsieve.tex','fourthsemi.pdf','fifthmain.pdf','fifthtwo.pdf','fifthtransfer.pdf','fifthswitch.pdf','threshold.pdf','absolute.pdf','fourthlinear.pdf']:
        if Path(f).exists():
            z.write(f,'dependencies/'+f)
        elif (Path('dependencies')/f).exists():
            z.write(Path('dependencies')/f)
with zipfile.ZipFile('ParityReport.zip') as z:
    assert z.testzip() is None
