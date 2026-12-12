"""Create the vector illustrations for the paper and the repository page."""
import json
import os
from pathlib import Path
from itertools import product
from fractions import Fraction
os.environ.setdefault("SOURCE_DATE_EPOCH","1797033600")
os.environ["OPENBLAS_NUM_THREADS"]="1"
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import NullLocator
from matplotlib.colors import LinearSegmentedColormap
from matplotlib.patches import Rectangle
import numpy as np

ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/"paper"/"figures"
OUT.mkdir(parents=True,exist_ok=True)
INK="#132c46"
DARK="#385068"
GRAY="#d6dfe6"
MIST="#e3f3f2"
SEA="#006f70"
OCHRE="#bb4d18"
BLUE="#28569d"
mpl.rcParams.update({
    "font.family":"DejaVu Sans", "mathtext.fontset":"dejavusans",
    "font.size":9.3, "text.color":INK,"axes.labelcolor":DARK,
    "axes.labelsize":9.5,"axes.spines.top":False,"axes.spines.right":False,
    "axes.edgecolor":GRAY,"xtick.color":DARK,"ytick.color":DARK,
    "xtick.labelsize":8.5,"ytick.labelsize":8.5,
    "xtick.major.size":0,"ytick.major.size":0,"axes.axisbelow":True,
    "pdf.fonttype":42,"svg.hashsalt":"waveform-v1","svg.fonttype":"path",
    "savefig.facecolor":"white","lines.solid_capstyle":"round"
})

def save(fig,name):
    fig.savefig(OUT/(name+".pdf"),metadata={"Creator":"scripts/figures.py","Title":name})
    if name=="rates":
        fig.savefig(ROOT/"docs"/"rates.svg",metadata={"Creator":"scripts/figures.py",
                    "Title":"Nested rate bounds for independent binary slopes at h = 0.55",
                    "Description":"Opposite entropy increments bound the rate from below and above. "
                    "The width falls to less than 2.4 times ten to the power minus seven bits per sign at length twelve."})
        svg=ROOT/"docs"/"rates.svg"
        lines=svg.read_bytes().splitlines()
        svg.write_bytes(b"".join(line.rstrip()+b"\n" for line in lines))
    plt.close(fig)

def geometry():
    fig=plt.figure(figsize=(8.0,2.65))
    ax=fig.add_axes([.072,.21,.344,.585])
    ax.grid(axis="y",color=GRAY,lw=.65)
    ax.axhline(0,color="#adbdca",lw=1,zorder=1)
    x=np.arange(5)
    paths=[[0,1,2,1,0],[0,-1,0,1,0],[0,-1,-2,-1,-2]]
    ax.fill_between(x,*paths[:2],color=MIST)
    for y,col,style in zip(paths,[SEA,BLUE,OCHRE],["-","--",":"]):
        ax.plot(x,y,color=col,ls=style,lw=2.2,marker="o",ms=3.3)
    ax.plot(4,0,marker="o",mfc="white",mec=INK,ms=6,mew=1.4)
    ax.set(xticks=x,yticks=[-2,-1,0,1,2],xlim=(-.06,4.06),ylim=(-2.25,2.25))
    ax.set_xlabel(r"Time $t/h$")
    ax.set_ylabel(r"Amplitude $f(t)/h$")
    ax.text(.49,1.23,"++−−",color=SEA,fontsize=8.2,weight="bold")
    ax.text(1.58,.19,"−++−",color=BLUE,fontsize=8.2,weight="bold")
    ax.text(0.83,-1.84,"−−+−",color=OCHRE,fontsize=8.2,weight="bold",ha="center")
    fig.text(.04,.91,"a    Four equal time steps",weight="bold",fontsize=10.4)
    words=np.array(sorted(product((-1,1),repeat=4),key=sum))
    path=words.cumsum(axis=1)
    right=path[:,None]-path[None,:]
    left=np.roll(right,1,axis=2)
    left[:,:,0]=0
    K=np.exp(-(.55**3)/6*(left**2+left*right+right**2).sum(axis=2))
    count=(path[:,-1]+4)//2
    mask=count[:,None]==count[None,:]
    cmap=LinearSegmentedColormap.from_list("overlap",["#ffffff","#cde8e5","#67b8b1","#126c74",INK])
    for i,(left,title) in enumerate([(.49,"b    All words"),(.762,"c    Endpoint record")]):
        ax=fig.add_axes([left,.175,.22,.665])
        ax.pcolormesh(K if not i else K*mask,cmap=cmap,shading="flat",
                      linewidth=0,edgecolors="face",antialiased=False,vmin=0,vmax=1)
        ax.invert_yaxis()
        ax.set_aspect("equal")
        ax.set_xticks([.5,3,8,13,15.5],["0","1","2","3","4"])
        ax.set_yticks([.5,3,8,13,15.5],["0","1","2","3","4"])
        ax.set_xlabel("Up steps")
        for loc in [1,5,11,15]:
            ax.axvline(loc,color="#899ead",lw=.42)
            ax.axhline(loc,color="#899ead",lw=.42)
        if i:
            for start,end in zip([0,1,5,11,15],[1,5,11,15,16]):
                ax.add_patch(Rectangle((start,start),end-start,end-start,fill=False,
                                       edgecolor=SEA,lw=.9))
        fig.text(left-.02,.91,title,weight="bold",fontsize=10.4)
    save(fig,"geometry")

def rates():
    table=json.loads((ROOT/"numeric"/"intervals.json").read_text(encoding="utf8"))
    assert Fraction(table["step"])==Fraction(11,20)
    N=np.array([row["n"] for row in table["rates"]])
    L,U=np.array([[float(x) for x in row["per_step"]] for row in table["rates"]]).T
    width=np.array([float(Fraction(v["per_step"][1])-Fraction(v["per_step"][0]))
                    for v in table["rates"]])
    fig=plt.figure(figsize=(8.0,2.99))
    ax=fig.add_axes([.096,.20,.359,.61])
    ax.grid(axis="y",color=GRAY,lw=.65)
    x=N[:7]
    ax.fill_between(x,L[:7],U[:7],color=MIST)
    ax.axhline((L[-1]+U[-1])/2,color=DARK,lw=.95,dashes=(2,3))
    ax.plot(x,U[:7],color=OCHRE,marker="^",ms=5.0,lw=1.7)
    ax.plot(x,L[:7],color=SEA,marker="o",ms=4.6,lw=1.7)
    ax.set_xticks(x)
    ax.set_xlim(1.82,8.2)
    ax.set_ylim(.601,.744)
    ax.set_yticks([.61,.64,.67,.70,.73])
    ax.text(3.29,.719,r"Upper    $T_N-T_{N-1}$",color=OCHRE,fontsize=9.3)
    ax.text(3.29,.624,r"Lower    $S_N-S_{N-1}$",color=SEA,fontsize=9.3)
    ax.set_ylabel("Bits per sign")
    ax.set_xlabel(r"Longer word length $N$")
    fig.text(.057,.91,"a    Nested bounds at "+r"$h=0.55$",fontsize=10.4,weight="bold")
    ax=fig.add_axes([.601,.20,.37,.61])
    ax.set_yscale("log")
    ax.set_xticks(N[::2])
    ax.set_ylim(6e-8,.39)
    ax.set_yticks([10.**(-i) for i in (1,2,3,4,5,6,7)])
    ax.yaxis.set_minor_locator(NullLocator())
    ax.grid(axis="y",color=GRAY,lw=.65)
    ax.set_xlim(1.6,12.42)
    ax.plot(N,width,lw=1.6,color=BLUE,marker="o",mfc="white",mew=1.4,ms=4)
    ax.plot(12,width[-1],"o",color=BLUE,ms=5.6)
    ax.annotate(r"$2.39\times 10^{-7}$",xy=(12,width[-1]),xytext=(8.63,1.25e-4),
                ha="left",color=BLUE,fontsize=9.4,weight="bold",
                arrowprops={"arrowstyle":"-","lw":.8,"color":BLUE,"shrinkA":2,"shrinkB":5,
                            "connectionstyle":"angle3,angleA=0,angleB=90"})
    ax.set_xlabel(r"Longer word length $N$")
    ax.set_ylabel("Bits per sign")
    fig.text(.557,.91,"b    Width on a logarithmic scale",fontsize=10.4,weight="bold")
    save(fig,"rates")

if __name__=="__main__":
    geometry()
    rates()
