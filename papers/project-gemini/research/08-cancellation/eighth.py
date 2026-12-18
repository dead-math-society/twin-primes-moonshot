"""Run in this directory with Python, PyMuPDF and pdflatex."""
from pathlib import Path
from subprocess import run
import shutil, sys, zipfile, fitz
parts=[
('eighthguide', 'Guide and proof sketches'),
('eighthmain', 'Cancellation across the 100-factor cutoff'),
('eighthalt', 'Cancellation after fixing the small primes'),
('eighthcube', 'A smaller norm after fixing the small primes'),
('eighthlevels', 'Several sieve levels for the same sum'),
('eighthrank', 'Cancellation across layers of a rank integral'),
('eighthunion', 'Two quadratic savings for signed intervals'),
('eighthenergy', 'Cancellation in the spatial Fourier comparison'),
('eightharith', 'Grouped switching at adjacent factor counts'),
('eighthdecay', 'Sharp absolute decay and faster signed decay'),
('eighthholder', 'The exponential rate for Hölder biases'),
('eighthanalytic', 'Superexponential cancellation from smooth sections')]
checks=['eighthmain_check.py', 'eighthposition_check.py', 'eighthalt_check.py', 'eighthcube_check.py','eighthlevels_check.py','tailcheck.py', 'eighthrank_check.py', 'eighthlayer_check.py', 'eighthunion_check.py', 'eighthenergy_check.py', 'eightharith_check.py', 'seventhwalk.py', 'seventhrank_check.py', 'seventhmain_check.py', 'sixthmain_check.py']
folder=Path("scratch/seq8")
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
    if name!='eighthguide':
        rects=merged[2].search_for(str(page+1)+'–'+str(page+len(doc)))
        assert len(rects)==1, (name, page+1, page+len(doc),rects)
        merged[2].insert_link({'kind':fitz.LINK_GOTO,'from':rects[0],'page':page,'to':fitz.Point(0,0)})
        if name.startswith('eighth') or not Path(name+'.pdf').exists(): shutil.copyfile(src, name+'.pdf')
merged.set_toc(toc)
merged.set_metadata({'title':'Cancellation across the 100-factor cutoff','subject':'Small prime factors, signed sums and sharp decay estimates'})
merged.save("CancellationReport.pdf",garbage=4,deflate=True)
check=fitz.open('CancellationReport.pdf')
print([(label,n) for lev,label,n in check.get_toc() if lev==1])
assert len(check)==75
assert all(len(p.get_text())>400 and '??' not in p.get_text() for p in check)
assert sum(t["kind"]==fitz.LINK_GOTO for t in check[2].get_links())==len(parts)-1
assert all(0<=link['page']<len(check) for p in check for link in p.get_links() if link['kind']==fitz.LINK_GOTO)
print('links',sum(len(p.get_links()) for p in check))
for page in check:
    page.get_pixmap(matrix=fitz.Matrix(.25,.25))
shutil.copyfile(folder/'eighthguide.pdf','CancellationGuide.pdf')
with zipfile.ZipFile('CancellationReport.zip','w',compression=zipfile.ZIP_DEFLATED) as z:
    for f in [a+'.tex' for a,_ in parts]+['eighth.py', 'NOTES8.md', 'seventhwalk.tex', 'eighthcount.cpp', 'eighthhigh.raw', 'eighthlow.raw', 'sixthoptimal_check.cpp', 'eighthunion.raw', 'eighthunion_pos.cpp', 'eighthunion_check.cpp', 'eighthrank2.txt', 'eighthlayer.cpp', 'CancellationGuide.pdf', 'CancellationReport.pdf']+checks:
        z.write(f)
    for a,b in parts[1:]:
        z.write(folder/(a+'.pdf'),'articles/'+a+'.pdf')
    for f in ['RankReport.pdf', 'seventhmain.pdf', 'seventhrank.pdf', 'seventhshape.pdf', 'seventhswitch.pdf', 'seventhscale.pdf', 'seventhunion.pdf', 'seventhmain.tex', 'seventhscale_check.py', 'sixthoptimal.tex', 'absolute.tex', 'fifthswitch.tex', 'absolute.pdf', 'ParityReport.pdf', 'sixthmain.pdf', 'sixthmain.tex', 'sixthoptimal.pdf', 'sixthscale.pdf', 'sixthscale_check.py', 'sixthsieve.pdf', 'sixthsieve_check.py', 'sixthshape.pdf', 'sixthtransfer.pdf', 'SequenceReport.pdf', 'fourthsieve.pdf', 'fourthsieve.tex', 'fourthsemi.pdf', 'fifthmain.pdf', 'fifthtwo.pdf', 'fifthtransfer.pdf', 'fifthswitch.pdf', 'threshold.pdf', 'fourthlinear.pdf']:
        src=Path(f) if Path(f).exists() else Path('dependencies')/f
        z.write(src,'dependencies/'+f)
with zipfile.ZipFile('CancellationReport.zip') as z:
    assert z.testzip() is None
