from survey import *
for repo,num in [(L,77764),(L,77874),(L,99888),(L,126375),(L,386427),(D,12477)]:
 for path in ("issues/{}/comments","pulls/{}/comments"):
    key="comments"+str(num)+path[0]
    out=gh("repos/"+repo+"/"+path.format(num)+"?per_page=100",key)
    print(num,path,len(out),flush=True)
    for obj in out:
        s=obj["body"]; print(s[:100],re.findall(r".{0,25}(?:3m|3 m|mod(?:ulo)?[ -]?3|3\s*\*\s*m|369518|301897|R_q|479037).{0,80}",s,re.I)[:4],flush=True)
search("issues",'repo:FlareZ123/sniper in:title,body,comments "479037"',"sniperid")
t=tree(L,"HEAD:proofs",False)
if t:
    for item in t["tree"]:
        if "479037" in item["path"]:print(item)
readfile(L,"statements/mo-369518.lean","leftother")
print(Path("leftother.txt").read_text(encoding="utf8")[:300])
search("code",'"A301897" language:Lean',"a3lean")
