(** Federer (1969), 4.2.26, p. 429: "Taking u, E_r, C as above we then
    see that, for L^1 almost all r, F^nu_C[(Q_i - dR_i) restricted E_r]
    -> 0 as i -> oo and <(T)^nu, u, r+> = d[(T)^nu restricted E_r] -
    (dT)^nu restricted E_r equals the congruence class modulo nu of the
    F^nu_C limit of the currents d(R_i restricted E_r) - Q_i restricted
    E_r = <R_i, u, r+> + (dR_i - Q_i) restricted E_r, hence there exists
    a current Z_r in F_(m,C)(U) with (Z_r)^nu = <(T)^nu, u, r+> and lim
    F^nu_C(Z_r - <R_i, u, r+>) = 0".  Misprint: Z_r lies in
    F_(m-1,C)(U) (the slices have dimension m - 1); the printed index m
    is formalised as m - 1 = j for T of dimension m = j + 1. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology
  num_normedtype normedtype ereal lra ring.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct LipschitzUP LipschitzBasic
  MetricLocalLipschitzContinuity SmoothCompactSet CurrentDomain
  CurrentSpaces CurrentBoundary CurrentBoundarySupport CurrentSupportGeometry
  CurrentMassSealed CurrentMassBasic CurrentIntegrationCriterion
  CurrentMeasurableRestriction CurrentSlicesUP NormalCurrentsUP
  RectifiableCurrentApproximationUP RectifiableCurrentBasic
  IntegralCurrentClassesUP IntegralCurrentAlgebra IntegralCurrentInclusions
  IntegralCurrentMonotone IntegralCurrentNegate LebesgueScalarMeasure
  FlatChainsModNuSize FlatChainsModNuCongruence FlatChainsModNuInterior
  FlatChainsModNuMass FlatChainsModNuBoundary FlatChainsModNuSlice
  FlatChainsModNuBoundaryApprox FlatChainsModNuNormalMass
  FlatChainsModNuSublevelLimit FlatChainsModNuSplit
  FlatChainsModNuSublevelDelta.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [nu_zmod_swap_sub]: Federer 4.2.26, p. 429, "d(R_i
    restricted E_r) - Q_i restricted E_r = <R_i, u, r+> + (dR_i - Q_i)
    restricted E_r"; algebraic supporting lemma: (x - y) - (z - w) =
    (x - z) + -(y - w) in an abelian group. *)
Lemma nu_zmod_swap_sub (V:zmodType) (x y z w:V):(x-y)-(z-w)=(x-z)+-(y-w).
Proof. by rewrite !opprB addrACA [RHS]addrACA; congr (_+_); exact: addrC. Qed.

(** Source for [nu_slice_split_algebra]: Federer 4.2.26, p. 429,
    "d(R_i restricted E_r) - Q_i restricted E_r = <R_i, u, r+> + (dR_i -
    Q_i) restricted E_r"; algebraic supporting lemma: with bSA = bS - bA
    and B = bA - sl, bS - S' - sl = bSA - ((S' - P) + (P - B)). *)
Lemma nu_slice_split_algebra (W:zmodType) (bS bA S' P B sl bSA:W):
  bSA=bS-bA->B=bA-sl->bS-S'-sl=bSA+-((S'-P)+(P-B)).
Proof.
move=>-> ->; rewrite addrA subrK -nu_zmod_swap_sub opprB.
by congr (_+_); rewrite addrAC subrr add0r.
Qed.

(** Source for [nu_three_quarters]: Federer 4.2.26, p. 429, "lim
    F^nu_C(Z_r - <R_i, u, r+>) = 0"; arithmetic supporting lemma:
    e/4 + (e/4 + e/4) < e for e > 0. *)
Lemma nu_three_quarters (R:realType) (e:R):0<e->e/4+(e/4+e/4)<e.
Proof. by move=>he; lra. Qed.

(** Source for [nu_ae_on_and3]: Federer 4.2.26, p. 429, "for L^1 almost
    all r"; supporting lemma: three L^1 almost everywhere properties on A
    imply every property they jointly imply. *)
Lemma nu_ae_on_and3 (R:realType) (A P1 P2 P3 P:set R):
  measure_almost_everywhere_on (@lebesgue_scalar_measure R) A P1->
  measure_almost_everywhere_on (@lebesgue_scalar_measure R) A P2->
  measure_almost_everywhere_on (@lebesgue_scalar_measure R) A P3->
  (forall r,P1 r->P2 r->P3 r->P r)->
  measure_almost_everywhere_on (@lebesgue_scalar_measure R) A P.
Proof.
rewrite /measure_almost_everywhere_on=>h1 h2 h3 hP.
have hL1:=@lebesgue_scalar_is_measure R.
apply: (measure_null_subset hL1 (B:=(A `\` P1) `|` (A `\` P2) `|` (A `\` P3))).
  move=>r [hr hnP].
  case: (pselect (P1 r))=>p1; last by left; left.
  case: (pselect (P2 r))=>p2; last by left; right.
  case: (pselect (P3 r))=>p3; last by right.
  by case: hnP; exact: hP.
exact: (measure_null_union hL1 (measure_null_union hL1 h1 h2) h3).
Qed.

Section NuSliceLimit.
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
Local Notation M p T:=(@CurrentMass.value R h2 n p U hU T).
Local Notation bd p T:=(@current_boundary R h2 n p U hU T).
Local Notation spt p T:=(@current_support R h2 n U hU p T).
Local Notation reprC p T:=
  (@is_integration_representable_current R h2 n p U hU T).
Local Notation IFIn E p T:=
  (@is_integral_flat_current_supported_in R h2 n U hU p E T).
Local Notation IntgIn E p T:=
  (@is_integral_current_supported_in R h2 n U hU p E T).
Local Notation GIF p T:=(@is_integral_flat_current R h2 n U hU p T).
Local Notation Fnu E p T:=(@nu_flat_size R h2 n U hU E nu p T).
Local Notation Mnu p T:=(@nu_mass R h2 n U hU nu p T).
Local Notation Cong p T S:=(@nu_congruent R h2 n U hU nu p T S).
Local Notation L1:=(@lebesgue_scalar_measure R).
Local Notation hcont hLip:=
  (metric_local_lipschitz_continuous_whole (metric_lipschitz_is_local hLip)).
Local Notation res u hLip p T hT r:=(@current_measurable_restriction R h2 n p
  U hU T hT (@current_slice_closed_sublevel R n U u r)
  (@current_slice_closed_sublevel_measurable R h2 n U hU u (hcont hLip) p
    T hT r)).

(** Source for [nu_slice_representative]: Federer 4.2.26, p. 429,
    "<(T)^nu, u, r+> = d[(T)^nu restricted E_r] - (dT)^nu restricted
    E_r".  Definition: the representative built from the
    representatives [nu_split_part] of (T)^nu restricted E_r and (dT)^nu
    restricted E_r, E_r = {x: u(x) <= r}; it is a slice modulo nu when
    E_r splits T and dT (for instance when M^nu(T) + M^nu(dT) < oo,
    [federer_4_2_26_sublevel_splits]). *)
Definition nu_slice_representative j (u:X->R) (r:R) (T:C j.+1):C j:=
  bd j (@nu_split_part R h2 n U hU nu j.+1 [set x:UT|u (set_val x)<=r] T)-
  @nu_split_part R h2 n U hU nu j [set x:UT|u (set_val x)<=r] (bd j T).

(** Source for [nu_congruent_sub]: Federer 4.2.26, p. 424, congruence
    modulo nu is compatible with the group operations of F_m(U).
    Supporting lemma: A = A' and B = B' mod nu imply A - B = A' - B'. *)
Lemma nu_congruent_sub m (A A' B B':C m):
  Cong m A A'->Cong m B B'->Cong m (A-B) (A'-B').
Proof.
move=>[E1 h1] [E2 h2']; pose E:=smooth_compact_union E1 E2.
exists E; apply/eqP; rewrite eq_le.
rewrite (@nu_flat_size_nonnegative R h2 n U hU E nu m) andbT.
have ->:A-B-(A'-B')=(A-A')+-(B-B') by exact: nu_zmod_swap_sub.
apply: le_trans (@nu_flat_size_add_any R h2 n U hU nu E m _ _) _.
rewrite (@nu_flat_size_opp R h2 n U hU E nu m).
have hE1:smooth_compact_carrier E1 `<=` smooth_compact_carrier E.
  by move=>x hx; left.
have hE2:smooth_compact_carrier E2 `<=` smooth_compact_carrier E.
  by move=>x hx; right.
apply: le_trans (leeD (@nu_flat_size_mono R h2 n U hU nu E1 E m _ hE1)
  (@nu_flat_size_mono R h2 n U hU nu E2 E m _ hE2)) _.
by rewrite h1 h2' adde0.
Qed.

Variable u:X->R.
Hypothesis hLip:@is_metric_lipschitz R XT (real_line_metric R) setT u.
Variables K CC:Index.
Hypothesis hKC:forall x,smooth_compact_carrier K x->
  Int (smooth_compact_carrier CC) x.
Variable j:nat.
Variable T:C j.+1.
Hypothesis hT:GIF j.+1 T.
Hypothesis hTK:forall x,spt j.+1 T x->Int (smooth_compact_carrier K) x.
Variables (Rs:nat->C j.+1) (Qs:nat->C j).
Variable hRr:forall i,reprC j.+1 (Rs i).
Variable hDr:forall i,reprC j.+1 (Rs i.+1-Rs i).
Variable hQr:forall i,reprC j (Qs i).
Variable hEr:forall i,reprC j (Qs i.+1-Qs i).
Variable hBr:forall i,reprC j (bd j (Rs i)).
Variable hGr:forall i,reprC j (Qs i-bd j (Rs i)).

(** Source for [federer_4_2_26_slice_limit]: Federer 4.2.26, p. 429,
    "for L^1 almost all r, F^nu_C[(Q_i - dR_i) restricted E_r] -> 0 ...
    and <(T)^nu, u, r+> = d[(T)^nu restricted E_r] - (dT)^nu restricted
    E_r equals the congruence class modulo nu of the F^nu_C limit of the
    currents d(R_i restricted E_r) - Q_i restricted E_r = <R_i, u, r+> +
    (dR_i - Q_i) restricted E_r, hence there exists a current Z_r in
    F_(m,C)(U) with (Z_r)^nu = <(T)^nu, u, r+> and lim F^nu_C(Z_r -
    <R_i, u, r+>) = 0".  Direct formalisation for m = j + 1 > 0, with
    N^nu(T) < oo as M^nu(T) < oo and M^nu(dT) < oo, R_i and Q_i
    approximating sequences of T and dT with sum F^nu_K(Q_i - dR_i)
    <= 1 ([federer_4_2_26_boundary_approximation]), on an interval
    (a,b) with a < u < b on K (as [federer_4_2_26_sublevel_delta]).
    Z_r lies in F_(m-1,C)(U) (printed F_(m,C)(U), misprint).  Proof
    detail: for r in Delta for T and for dT and with bounded partial
    sums of F^nu_C[(Q_i - dR_i) restricted E_r], Z_r = dS_r - S'_r
    with S_r, S'_r the F^nu_C limits of R_i, Q_i restricted E_r; the
    estimate uses F^nu_C(dY) <= F^nu_C(Y) (p. 424). *)
Theorem federer_4_2_26_slice_limit (a b:R):
  (Mnu j.+1 T< +oo)%E->(Mnu j (bd j T)< +oo)%E->
  nu_approximating_sequence nu K T Rs->
  nu_approximating_sequence nu K (bd j T) Qs->
  (forall N,(\sum_(i<N) Fnu K j (Qs i-bd j (Rs i))<=1%:E)%E)->
  (forall x,smooth_compact_carrier K x->a<u x<b)->a<b->
  measure_almost_everywhere_on L1 `]a,b[ [set r|exists Z:C j,IFIn CC j Z/\
    Cong j Z (nu_slice_representative u r T)/\
    forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->
      (Fnu CC j (Z-@current_slice_plus R h2 n j U hU u (hcont hLip) (Rs i)
        (hRr i) (hBr i) r)<e%:E)%E].
Proof.
move=>hMT hMB [hRI [hsumR [hRF [hRM _]]]] [hQI [hsumQ [hQF [hQM _]]]] hser
  hab hlt.
have hB:GIF j (bd j T).
  by case: hT=>E hE; exists E; exact: (nu_flat_boundary_integral_flat hE).
have hBK x:spt j (bd j T) x->Int (smooth_compact_carrier K) x.
  by move=>hx; apply: hTK; exact: (current_boundary_support_subset hx).
have [hae1 hDS1]:=federer_4_2_26_sublevel_delta hLip hKC hRI hRr hDr hT hTK
  hMT hsumR hRF hRM hab hlt.
have [hae2 hDS2]:=federer_4_2_26_sublevel_delta hLip hKC hQI hQr hEr hB hBK
  hMB hsumQ hQF hQM hab hlt.
have hDI i:IntgIn K j (Qs i-bd j (Rs i)).
  exact: (integral_current_add_supported (hQI i)
    (integral_current_negate_supported
      (integral_current_boundary_supported (hRI i)))).
have hae3:=nu_sublevel_series_ae hLip hKC hGr hlt hDI (ex_intro _ 1 hser).
apply: (nu_ae_on_and3 hae1 hae2 hae3)=>r hd1 hd2 hd3.
have [S [hSC [hSlim [_ hScg]]]]:=hDS1 r hd1.
have [S' [hS'C [hS'lim [_ hS'cg]]]]:=hDS2 r hd2.
exists (bd j S-S'); split.
  exact: (integral_flat_current_subtract_supported
    (nu_flat_boundary_integral_flat hSC) hS'C).
split; first exact: (nu_congruent_sub (nu_congruent_boundary hScg) hS'cg).
move=>e he; have he4:0<e/4 by rewrite divr_gt0.
have [N1 hN1]:=hSlim _ he4.
have [N2 hN2]:=hS'lim _ he4.
have [B3 hB3]:=hd3.
have hge k:(0<=Fnu CC j (res u hLip j (Qs k-bd j (Rs k)) (hGr k) r))%E.
  exact: (@nu_flat_size_nonnegative R h2 n U hU CC nu j).
have [N3 hN3]:=nu_series_tail_small hge hB3 he4.
exists (maxn N1 (maxn N2 N3))=>i hi.
have hi1:(N1<=i)%N by apply: leq_trans hi; exact: leq_maxl.
have hi23:(maxn N2 N3<=i)%N by apply: leq_trans hi; exact: leq_maxr.
have hi2:(N2<=i)%N by apply: leq_trans hi23; exact: leq_maxl.
have hi3:(N3<=i)%N by apply: leq_trans hi23; exact: leq_maxr.
have t3:=hN3 i i.+1 hi3 (leqnSn i); rewrite big_nat1 in t3.
have eB:=@nu_flat_sublevel_boundary R h2 n U hU u hLip j (Rs i) (hRr i)
  (hBr i) r.
have eS:bd j (S-res u hLip j.+1 (Rs i) (hRr i) r)=
    bd j S-bd j (res u hLip j.+1 (Rs i) (hRr i) r) by rewrite raddfB.
rewrite (@nu_slice_split_algebra _ _ _ S' (res u hLip j (Qs i) (hQr i) r) _ _ _
  eS eB).
have hQBr:reprC j ((Qs i-bd j (Rs i))+bd j (Rs i)).
  by rewrite subrK; exact: hQr i.
have hM1:=rectifiable_current_finite_mass
  (integral_current_is_rectifiable_supported (hDI i)).
have hM2:=rectifiable_current_finite_mass
  (integral_current_is_rectifiable_supported
    (integral_current_boundary_supported (hRI i))).
have hM3:(M j ((Qs i-bd j (Rs i))+bd j (Rs i))< +oo)%E.
  rewrite subrK; exact: (rectifiable_current_finite_mass
    (integral_current_is_rectifiable_supported (hQI i))).
have ea:=@nu_flat_sublevel_add R h2 n U hU u hLip j _ _ (hGr i) (hBr i) hQBr r
  hM1 hM2 hM3.
have ec:=@nu_flat_sublevel_congr R h2 n U hU u hLip j _ _ hQBr (hQr i) r
  (subrK (bd j (Rs i)) (Qs i)).
have eD:res u hLip j (Qs i-bd j (Rs i)) (hGr i) r=
    res u hLip j (Qs i) (hQr i) r-res u hLip j (bd j (Rs i)) (hBr i) r.
  by rewrite -ec ea addrK.
rewrite -eD.
apply: le_lt_trans (@nu_flat_size_add_any R h2 n U hU nu CC j _ _) _.
rewrite (@nu_flat_size_opp R h2 n U hU CC nu j).
apply: le_lt_trans (leeD (lexx _)
  (@nu_flat_size_add_any R h2 n U hU nu CC j _ _)) _.
have b1:=@federer_4_2_26_boundary_bound R h2 n U hU CC nu j
  (S-res u hLip j.+1 (Rs i) (hRr i) r).
apply: le_lt_trans (leeD (le_trans b1 (ltW (hN1 i hi1)))
  (leeD (ltW (hN2 i hi2)) (ltW t3))) _.
by rewrite -!EFinD lte_fin; exact: nu_three_quarters.
Qed.

End NuSliceLimit.
