(** Federer (1969), 4.2.26, p. 427: the Daniell integral ||T||^nu
    satisfies "spt ||T||^nu = spt^nu(T)".  This file proves the inclusion
    spt ||T||^nu c spt^nu(T) ([federer_4_2_26_weak_variation_support]):
    if x does not belong to spt Y for some Y = T mod nu, then an
    approximating sequence of Y relative to a closed tube about spt Y
    avoiding x computes ||T||^nu ([federer_4_2_26_weak_variation_unique]),
    and its Daniell integrals vanish on K(U ~ tube).  The support of a
    Daniell integral on K(U) is [compact_support_daniell_support]. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology num_normedtype
  normedtype ereal lra ring.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct LipschitzUP SmoothCompactSet SmoothCompactNeighbourhoods
  FiniteCoordinates CurrentDomain SubtypeCompactHausdorff CurrentSpaces
  CurrentSupportGeometry CurrentMassSealed CurrentMassBasic
  CurrentIntegrationCriterion NormalCurrentsUP
  IntegralCurrentClassesUP IntegralCurrentInclusions
  EuclideanClosedSupportTube EuclideanClosedSupportTubeNorm
  IsotropyGroupTopology FlatChainsModNuSize FlatChainsModNuCongruence
  FlatChainsModNuInterior FlatChainsModNuRepresentative FlatChainsModNuMass
  FlatChainsModNuMassApprox
  FlatChainsModNuBoundaryApprox FlatChainsModNuRealLimits
  FlatChainsModNuWeakVariation FlatChainsModNuVariationUnique
  FlatChainsModNuVariationTotal.
From Federer Require Import CompactSupportFunctionUP
  CompactSupportDaniellSupport.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuVariationSupport.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable nu:nat.
Local Notation UT:=(current_domain R n U).
Local Notation Index:=(smooth_compact_set hNX U).
Local Notation Int A x:=(norm_domain_interior NX A x).
Local Notation C p:=(@current_space R h2 n U hU p).
Local Notation spt p T:=(@current_support R h2 n U hU p T).
Local Notation reprC p T:=
  (@is_integration_representable_current R h2 n p U hU T).
Local Notation GIF p T:=(@is_integral_flat_current R h2 n U hU p T).
Local Notation Mnu p T:=(@nu_mass R h2 n U hU nu p T).
Local Notation Cong p T S:=(@nu_congruent R h2 n U hU nu p T S).
Local Notation tube A r:=(@euclidean_closed_support_tube R n A r).

(** Source for [nu_support_tube_index]: Federer 4.2.26, p. 427,
    "spt ||T||^nu = spt^nu(T)"; supporting lemma: for Y in F_m(U) and x
    not in spt Y there is a closed tube about spt Y, compact and
    contained in U, whose interior contains spt Y and which avoids x. *)
Lemma nu_support_tube_index m (Y:C m) (x:X):
  GIF m Y->~ spt m Y x->
  exists d:R,0<d/\tube (spt m Y) d `<=` U/\
    compact [set y:XT|tube (spt m Y) d y]/\
    (forall y,spt m Y y->Int (tube (spt m Y) d) y)/\~ tube (spt m Y) d x.
Proof.
move=>[K1 hK1] hxY.
have hcpt:=nu_flat_support_compact hK1.
have [K0 hK0]:=@smooth_compact_neighbourhood_exists R X NX hNX n
  (@coordinate_basis R n) (@coordinate_basisP R n) U hU
  (nu_flat_support_index hK1).
have [xi [hxi hxiW]]:=nu_flat_tube_meet_inside (P:=spt m Y) (Q:=spt m Y)
  (W:=[set y|Int (smooth_compact_carrier K0) y]) hcpt hcpt
  (fun y hy=>nu_flat_interior_open hy) (fun y hy _=>hK0 y hy).
have [xi2 [hxi2 hsep]]:exists xi2:R,0<xi2/\
    forall y,tube (spt m Y) xi2 y->tube [set x] xi2 y->set0 y.
  apply: (nu_flat_tube_meet_inside hcpt (@compact_set1 XT x)).
    by move=>y [].
  by move=>y hy hyx; apply: hxY; rewrite -hyx.
pose d:=Num.min xi xi2/2.
have hmin0:0<Num.min xi xi2 by rewrite lt_min hxi hxi2.
have hd:0<d by rewrite /d divr_gt0.
have hdxi:d<xi.
  have:Num.min xi xi2<=xi by rewrite ge_min lexx.
  rewrite /d; lra.
have hdxi2:d<xi2.
  have:Num.min xi xi2<=xi2 by rewrite ge_min lexx orbT.
  rewrite /d; lra.
have hmono (A:set X) (s:R) y:d<s->tube A d y->tube A s y.
  by move=>hs hy; exact: (norm_domain_interior_member hNX
    (nu_flat_tube_interior hs hy)).
exists d; split=>//; split.
  move=>y hy; apply: (smooth_compact_in_domain K0 y).
  apply: (norm_domain_interior_member hNX).
  exact: (hxiW y (hmono _ _ _ hdxi hy) (hmono _ _ _ hdxi hy)).
split.
  exact: (@euclidean_closed_support_tube_norm_compact R n (spt m Y) d hcpt).
split.
  move=>y hy; apply: (nu_flat_tube_interior hd).
  exact: euclidean_closed_support_tube_includes (lexx 0) y hy.
move=>hx; apply: (hsep x (hmono _ _ _ hdxi2 hx)).
exact: euclidean_closed_support_tube_includes (ltW hxi2) x (erefl x).
Qed.

(** Source for [federer_4_2_26_weak_variation_support]: Federer 4.2.26,
    p. 427, "spt ||T||^nu = spt^nu(T)", the inclusion
    spt ||T||^nu c spt^nu(T).  Direct formalisation; spt ||T||^nu is the
    support of the Daniell integral on K(U) (2.5.14), spt^nu(T) =
    cap {spt Y: Y in F_m(U), Y = T mod nu} ([nu_support]).  Proof
    detail supplied: for x not in spt Y, Y = T mod nu, take a closed tube
    H about spt Y avoiding x and an approximating sequence of Y in
    I_(m,H)(U); ||T||^nu = ||Y||^nu by
    [federer_4_2_26_weak_variation_unique], and ||Y_i||(f) = 0 for f in
    K(U ~ H). *)
Theorem federer_4_2_26_weak_variation_support (K:Index) m (T:C m)
    (Rs:nat->C m) (hRr:forall i,reprC m (Rs i)):
  GIF m T->(forall x,spt m T x->Int (smooth_compact_carrier K) x)->
  nu_approximating_sequence nu K T Rs->(Mnu m T< +oo)%E->
  compact_support_daniell_support (nu_weak_variation_limit hRr) `<=`
    [set x:UT|@nu_support R h2 n U hU nu m T (set_val x)].
Proof.
move=>hT hTK happ hMT x hx Y hY hYT.
apply: contrapT=>hxY.
have [d [hd [hdU [hdc [hYd hxd]]]]]:=nu_support_tube_index hY hxY.
pose KY:=@Build_smooth_compact_set R X NX hNX U (tube (spt m Y) d) hdU hdc.
have [Rs' hRs']:=@federer_4_2_26_mass_approximating_sequence R h2 n U hU nu
  KY m Y hY hYd.
have hRa':nu_approximating_sequence nu KY Y Rs'.
  case: hRs'=>[hI [hS hrest]]; split=>//; split=>//; by exists 3.
have hRr' i:reprC m (Rs' i).
  exact: (integral_current_normal_supported (hRa'.1 i)).1.1.1.
have hMY:Mnu m Y=Mnu m T by exact: federer_4_2_26_mass_congruence hYT.
have hTY:Cong m T Y by exact: nu_congruent_sym hYT.
apply: hx.
exists (set_val @^-1` (~` tube (spt m Y) d):set UT); last exact: hxd.
split.
  have hop:@open XT (~` tube (spt m Y) d).
    by rewrite openC; exact: compact_closed (@metric_hausdorff R XT) hdc.
  exact: ((@continuousP UT XT set_val).1 (@set_type_val_continuous XT U) _
    hop).
move=>f hf hfW.
rewrite (federer_4_2_26_weak_variation_unique (K':=KY) hRr hRr' hT hY hTK hYd
  hTY hMT happ hRa' hf).
have hMY':(Mnu m Y< +oo)%E by rewrite hMY.
have hl:=nu_weak_variation_limit_eps (K:=KY) hRr' hY hYd hRa' hMY' hf.
apply: (nu_eps_unique hl)=>e he; exists 0%N=>i _ /=.
rewrite (nu_variation_cutoff_integral (c:=0) hRr' (hRa'.1 i) hf).
  by rewrite mul0r subrr normr0.
move=>y hy; apply: contrapT=>hy0.
exact: hfW y (@subset_closure UT _ y hy0) hy.
Qed.

End NuVariationSupport.
