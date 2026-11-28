#[path = "../apparent.rs"] mod apparent;
#[path = "../search.rs"] mod search;
use apparent::LinkMode;
use feasnum_kernel::{arena::Arena,derivations::*,kernel::Proof};
fn case(name:&str,h:usize,n:usize,tree:bool,mode:Option<LinkMode>,budget:Option<u128>) -> Result<(),String> {
    let mut a=Arena::new(); let theta=theta_term(&mut a,h,if name=="boolos"{1usize.checked_shl(n as u32).ok_or("numeral overflow")?}else{n});
    let t=if matches!(name,"fr"|"sg"){t1_classical_theory(&mut a,theta)}else{t1_theory(&mut a,theta)}.map_err(|e|e.0)?;
    let mut p=Proof::new();
    let root=match name {
        "direct"=>refute_direct(&mut a,&t,&mut p,n),
        "lemma"=>refute_lemma_s8(&mut a,&t,&mut p),
        "boolos"=>refute_boolos_chain(&mut a,&t,&mut p,n),
        "cuts"=>refute_cuts(&mut a,&t,&mut p,h,n),
        "fr"=>refute_ferrante_rackoff(&mut a,&t,&mut p,h,n),
        "sg"=>refute_solovay_graph(&mut a,&t,&mut p,h,n),
        _=>return Err("unknown derivation".into())
    }.map_err(|e|e.0)?;
    let r=apparent::replay(&a,&t,&p,root,tree,mode)?;
    print!("{name} h={h} n={n} tree={tree} mode={mode:?} lines={} writes={} ids={} before_final={} id_ticks={}",r.lines,r.writes,r.ids,r.before_final_id,r.final_id);
    let total=r.writes as u128+r.ids as u128+r.arrows.as_ref().map_or(0,|a|a.product_ticks);
    if let Some(b)=budget{print!(" budget={b} verdict={}",if b>=total{"real"}else{"apparent"});}
    print!(" total_ticks={total}");
    if let Some(f)=r.arrows {print!(" seeds={} F_tilde={} max_size={} max_ground={} open={}",f.seeds,f.count,f.max_size,f.ground,f.open);}
    println!(); Ok(())
}
fn run() -> Result<(),String> {
    let args:Vec<_>=std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("--teeth")=>{apparent::teeth()?; search::teeth()?;println!("teeth passed");}
        Some("--search")=>search::run(&args[1..])?,
        Some("--case") if (6..=7).contains(&args.len())=>{
            let num=|i:usize|args[i].parse::<usize>().map_err(|e|e.to_string());
            case(&args[1],num(2)?,num(3)?,match args[4].as_str(){"dag"=>false,"tree"=>true,_=>return Err("expected dag or tree".into())},match args[5].as_str(){"id"=>None,"local"=>Some(LinkMode::Local),"detach"=>Some(LinkMode::Detach),"sealed"=>Some(LinkMode::Sealed),_=>return Err("expected id, local, detach or sealed".into())},args.get(6).map(|s|s.parse::<u128>()).transpose().map_err(|e|e.to_string())?)?;
        }
        None=>{
            for n in [8,64,1024] {case("direct",0,n,false,None,None)?;}
            case("lemma",0,8,false,None,None)?;case("boolos",0,10,false,None,None)?;
            for name in ["fr","sg"] {for h in [1,2] {case(name,h,10,false,None,None)?;}}
            for (h,n) in [(1,4),(1,8),(2,10)] {for tree in [false,true] {
                for mode in [LinkMode::Local,LinkMode::Detach,LinkMode::Sealed] {case("cuts",h,n,tree,Some(mode),None)?;}
            }}
        }
        _=>return Err("usage: apparent_check [--teeth | --search | --case NAME H N dag|tree id|local|detach|sealed [B]]".into())
    }
    Ok(())
}
fn main(){if let Err(e)=run(){eprintln!("{e}");std::process::exit(1);}}
