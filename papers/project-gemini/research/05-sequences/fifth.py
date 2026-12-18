"""Run in this directory with Python, PyMuPDF and pdflatex."""
from pathlib import Path
from subprocess import run
import shutil, sys, zipfile, fitz
parts=[
('fifthguide','Three-page guide'),
('fifthmain','The bound on the original composite sum'),
('fifthtail','A random walk and seven weighted steps'),
('fifthunion','Saving the overlap of translated intervals'),
('fifthswitch','A sharper sieve for products of many primes'),
('fifthtwo','Conditional rigidity from random cuts'),
('fifthmodel','Comparison sets on opposite sides of 2'),
('fifthtransfer','Testing parity on fewer moduli'),
('absolute','Appendix A • The absolute expansion'),
('fourthlinear','Appendix B • The earlier Fourier calculation'),
('threshold','Appendix C • Earlier parity models'),
('fourthsemi','Appendix D • The semiprime contribution')]
checks=['fifthmain_check.py','fifthtail_check.py','fifthsmooth_check.py','fifthunion_check.py','fifthmodel_check.py','threshold_check.py','fourthlinear_check.py','fourthsemi_check.py','tailcheck.py']
folder=Path("scratch/fifth")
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
    if name!='fifthguide':
        rects=merged[2].search_for(str(page+1)+'–'+str(page+len(doc)))
        assert len(rects)==1, (name, page+1, page+len(doc),rects)
        merged[2].insert_link({'kind':fitz.LINK_GOTO,'from':rects[0],'page':page,'to':fitz.Point(0,0)})
        if name.startswith('fifth') or not Path(name+'.pdf').exists(): shutil.copyfile(src, name+'.pdf')
merged.set_toc(toc)
merged.set_metadata({'title':'A tighter bound on the twin prime sum','subject':'Random intervals, factor distributions and parity'})
merged.save("SequenceReport.pdf",garbage=4,deflate=True)
check=fitz.open('SequenceReport.pdf')
print([(label,n) for lev,label,n in check.get_toc() if lev==1])
assert len(check)==72
assert all(len(p.get_text())>400 and '??' not in p.get_text() for p in check)
assert sum(t["kind"]==fitz.LINK_GOTO for t in check[2].get_links())==len(parts)-1
assert all(0<=link['page']<len(check) for p in check for link in p.get_links() if link['kind']==fitz.LINK_GOTO)
print('links',sum(len(p.get_links()) for p in check))
for page in check:
    page.get_pixmap(matrix=fitz.Matrix(.25,.25))
shutil.copyfile(folder/'fifthguide.pdf','SequenceGuide.pdf')
with zipfile.ZipFile('SequenceReport.zip','w',compression=zipfile.ZIP_DEFLATED) as z:
    for f in [a+'.tex' for a,_ in parts]+['fifth.py','fifthtail_check.cpp','fifthunion_check.cpp','NOTES5.md','SequenceGuide.pdf','SequenceReport.pdf']+checks:
        z.write(f)
    for a,b in parts[1:]:
        z.write(folder/(a+'.pdf'),'articles/'+a+'.pdf')
    for f in ['newtest.pdf', 'progress3.pdf']:
        if Path(f).exists():
            z.write(f,'dependencies/'+f)
        elif (Path('dependencies')/f).exists():
            z.write(Path('dependencies')/f)
with zipfile.ZipFile('SequenceReport.zip') as z:
    assert z.testzip() is None
