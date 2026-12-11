(** Federer (1969), 4.1.32, p. 392: after
    reducing to n=m, the current is the point
    join of its boundary. The previous join boundary
    identity and above-dimension vanishing prove this
    directly for every compact positive top-degree current.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness CurrentSpaces CurrentBoundary CurrentDirac
  CurrentDiracSmooth CurrentCompactElementaryPushforwards CurrentCompactBoundarySmooth
  CurrentDegreeTransportIdentity CurrentJoinSealed CurrentJoinLaws
  CurrentJoinBoundaryDegree CurrentJoinBoundaryFirstZero.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

Section CurrentCompactTopPointJoin.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n j:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full:=(fun _:X=>True).
Local Notation hFull:=(fun (x:X) (_:True)=>@norm_full_domain_interior R X NX x).
Variable T:@current_space R h2 n Full hFull j.+1.
Hypothesis hT:@compact (real_norm_metric_space hNX)
  (@current_support R h2 n Full hFull j.+1 T).
Variable u:X.
Local Notation P:=(@dirac_current R h2 n Full hFull u).
Local Notation hP:=(@current_compact_dirac_support R h2 n Full hFull u I).
Local Notation boundary:=(@current_boundary R h2 n j Full hFull T).
Local Notation hBoundary:=(@current_compact_boundary_compact R h2 n j Full hFull T hT).

(** Source for [current_compact_top_point_join_boundary]:
    T=delta_u join boundary T after the printed
    n=m reduction, Federer 4.1.32, p. 392.
    The current has positive top degree. Compactness
    alone suffices; no mass hypothesis is added. *)
Theorem current_compact_top_point_join_boundary:
  n=j.+1->T=@CurrentJoin.value R h2 n 0%N j P boundary hP hBoundary.
Proof.
move=>hTop.
have hDegree:(n<0+1+j.+1)%N by rewrite hTop /= ltnSn.
have hJoinZero:=@current_join_above_dimension R h2 n 0%N j.+1 P T hP hT hDegree.
have hFormula:=@current_join_boundary_first_zero R h2 n j P T hP hT.
rewrite /current_join_boundary /current_join_successor current_degree_transport_identity
  hJoinZero linear0 (@dirac_current_total R h2 n Full hFull u I hP)
  scale1r in hFormula.
apply/eqP;rewrite -subr_eq0;apply/eqP;exact:esym hFormula.
Qed.
End CurrentCompactTopPointJoin.
