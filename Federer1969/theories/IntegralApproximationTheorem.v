(** Federer (1969), 4.2.20, p. 417 (Approximation theorem): the proof.
    "In case m = 0 we take P = T and f = 1_(R^n).
    In case m > 0 we choose a positive number delta for which
      (1 + delta)^m delta + delta <= eps,  hence (1 + delta)^2 <= 1 + eps,
      2 delta <= eps,
    and apply 4.2.19 twice, first with R_1 = dT to obtain S_1 in I_m(R^n)
    and a diffeomorphism g_1 such that
      d(g_1# T - S_1) = g_1# dT - dS_1 in P_(m-1)(R^n),
    second with R_2 = g_1# T - S_1 to obtain S_2 in I_(m+1)(R^n) and a
    diffeomorphism g_2 such that
      P = g_2#(g_1# T - S_1) - dS_2 in P_m(R^n).
    Letting f = g_2 o g_1 we conclude
      N(P - f# T) <= N(g_2# S_1) + N(S_2) <= (1 + delta)^m delta + delta
      <= eps."
    The statement is [integral_approximation_4_2_20_statement]
    (IntegralApproximationStatement.v); 4.2.19 is [federer_4_2_19]
    (PolyhedralStraighteningTheorem.v).  The conclusions on Lip(f),
    Lip(f^-1), |f(x) - x|, spt P and f(x) = x, which the proof leaves to
    the reader, follow from those of 4.2.19 for g_1 and g_2 with
    (1 + delta)^2 <= 1 + eps and 2 delta <= eps. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormDiffeomorphismUP NormDiffeomorphismComposition NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct LipschitzUP TopologicalGroupUP SmoothCompactSet
  CurrentSpaces
  CurrentBoundary CurrentBoundarySquared CurrentBoundarySupport
  CurrentMassSealed CurrentMassBasic CurrentMassFiniteAlgebra
  CurrentFiniteMassLinearBound CurrentSliceFlatLength
  CurrentSupportLinearUnion FlatCurrentsUP CurrentLocallyFlatBoundary
  NormalCurrentsUP NormalCurrentBoundary IntegralCurrentClassesUP
  IntegralCurrentInclusions IntegralCurrentUnionInclusions
  IntegralCurrentUnionGroups PolyhedralCurrentUnion RectifiableZeroPolyhedral
  VectorSetSum EuclideanClosedSupportTube
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentFlatLipschitzPushforwardBoundary CurrentFlatLipschitzComposition
  CurrentFlatIdentityPushforward CurrentFlatLipschitzSupportAgreement
  CurrentNormalLipschitzMassBound PolyhedralStraighteningStatement
  PolyhedralStraighteningZero PolyhedralStraighteningFinal
  PolyhedralStraighteningFamily PolyhedralStraighteningCovering
  PolyhedralStraighteningTheorem IntegralApproximationStatement.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IntegralApproximationParameter.
Variable R : realType.

(** Source for [integral_approximation_parameter]: Federer 4.2.20,
    p. 417: "In case m > 0 we choose a positive number delta for which
    (1 + delta)^m delta + delta <= eps, hence (1 + delta)^2 <= 1 + eps,
    2 delta <= eps", here with m = k + 1. *)
Lemma integral_approximation_parameter (eps : R) (k : nat) :
  0 < eps -> exists delta : R, [/\ 0 < delta,
    (1 + delta) ^+ k.+1 * delta + delta <= eps,
    (1 + delta) ^+ 2 <= 1 + eps & 2 * delta <= eps].
Proof.
move=> heps.
pose c : R := 2 ^+ k.+1.
have hc : 0 <= c by apply: exprn_ge0.
pose B := (2 + c) * (1 + eps).
have hB : 0 < B by rewrite /B; clearbody c; clear -hc heps; nra.
have hB1 : 1 + eps <= B by rewrite /B; clearbody c; clear -hc heps; nra.
pose d := eps / B.
have hd0 : 0 < d by apply: divr_gt0.
have hdB : d * B = eps by rewrite /d mulfVK // gt_eqF.
have hd1 : d <= 1 by clearbody B d; clear -hB hB1 heps hdB; nra.
have h2c : (2 + c) * d <= eps.
  have e : (2 + c) * d * (1 + eps) = d * B by rewrite /B; ring.
  rewrite hdB in e.
  have hq : 0 <= (2 + c) * d.
    by apply: mulr_ge0 _ (ltW hd0); clearbody c; clear -hc; lra.
  move: ((2 + c) * d) e hq=> q e hq.
  by clearbody B d; clear -e hq heps; nra.
have hp : (1 + d) ^+ k.+1 <= 1 + d * c :=
  straightening_power_bound k.+1 (ltW hd0) hd1.
have hdc : 0 <= d * c by apply: mulr_ge0 (ltW hd0) hc.
have h1 : (1 + d) ^+ k.+1 * d <= (1 + d * c) * d := ler_wpM2r (ltW hd0) hp.
have hge : 1 + d <= (1 + d) ^+ k.+1.
  have h1d : 1 <= 1 + d by rewrite lerDl; exact: ltW.
  have hk := exprn_ege1 k h1d.
  by rewrite exprS; clearbody c B d; clear -hd0 hk; nra.
clearbody c B d.
exists d.
move: ((1 + d) ^+ k.+1) hge h1=> P hge h1.
have hmain : P * d + d <= eps by clear -hd0 hd1 hdc h1 h2c; nra.
split=> //.
- by rewrite expr2; clear -hd0 hge hmain; nra.
- by clear -hd0 hge hmain; nra.
Qed.
End IntegralApproximationParameter.

Section IntegralApproximationTube.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation tube := (@euclidean_closed_support_tube R n).

(** Source for [integral_approximation_image_tube]: supporting lemma;
    g(A) c {x : dist(x, A) <= delta} when |g(x) - x| <= delta for x in
    R^n; used for spt P in Federer 4.2.20, p. 417, with g# of 4.1.14,
    p. 371 (spt g# T c g(spt T)). *)
Lemma integral_approximation_image_tube (g : X -> X) (delta : R) :
  (forall x, NX (g x - x) <= delta) ->
  forall A : set X, g @` A `<=` tube A delta.
Proof.
move=> hg A _ [a ha <-].
rewrite /euclidean_closed_support_tube.
have -> : g a = a + (g a - a) by rewrite addrC subrK.
by apply: vector_set_sum_contains; [exact: ha | exact: hg a].
Qed.

(** Source for [integral_approximation_tube_far]: supporting lemma;
    dist(x, A) >= eps and r + s <= eps imply dist(x, B) >= s for
    B = {y : dist(y, A) <= r}, by the triangle inequality; used for
    f(x) = x in Federer 4.2.20, p. 417. *)
Lemma integral_approximation_tube_far (A : set X) (x : X) (r s eps : R) :
  r + s <= eps -> (forall a, A a -> eps <= NX (x - a)) ->
  forall b, tube A r b -> s <= NX (x - b).
Proof.
move=> hrs hx b.
rewrite /euclidean_closed_support_tube=> /vector_set_sum_membership.
move=> [a [v [ha [hv ->]]]].
have hxa := hx a ha.
have e : x - a = (x - (a + v)) + v by rewrite opprD addrA subrK.
have htri := real_seminorm_triangle hNX.1 (x - (a + v)) v.
rewrite -e in htri.
have hv' : NX v <= r := hv.
by clear -hrs hxa htri hv'; lra.
Qed.
End IntegralApproximationTube.

Section IntegralApproximationTheorem.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation U := (fun _ : X => True).
Local Notation hImage := (fun (x : X) (_ : True) => Logic.I).
Variable hU : forall x : X, U x -> norm_domain_interior NX U x.
Local Notation C p := (@current_space R h2 n U hU p).
Local Notation M p T := (@CurrentMass.value R h2 n p U hU T).
Local Notation bd p T := (@current_boundary R h2 n p U hU T).
Local Notation spt p T := (@current_support R h2 n U hU p T).
Local Notation flat p T := (@is_flat_current R h2 n p U hU T).
Local Notation N p T := (@current_normal_mass R h2 n U hU p T).
Local Notation integral p T := (@is_integral_current R h2 n U hU p T).
Local Notation integral_polyhedral p T :=
  (@is_integral_polyhedral_current R h2 n p U hU T).
Local Notation tube := (@euclidean_closed_support_tube R n).
Local Notation Push p g hLoc T hT :=
  (@CurrentFlatLipschitzPushforward.value R h2 n n p U U hU hU g hImage
    hLoc T hT).

(** Source for [integral_approximation_push_mass]: supporting lemma;
    M(g# T) <= L^p M(T) for a flat current T of degree p with finite mass
    and a map g with Lip(g) <= L, Federer 4.1.14, p. 370; used for
    N(g_2# S_1) in 4.2.20, p. 417. *)
Lemma integral_approximation_push_mass p (g : X -> X)
    (hLoc : @is_locally_metric_lipschitz R XT XT U g)
    (T : C p) (hT : flat p T) (L : R) :
  0 <= L -> (forall x y, NX (g x - g y) <= L * NX (x - y)) ->
  (M p T < +oo)%E ->
  (M p (Push p g hLoc T hT) <= (L ^+ p)%:E * M p T)%E.
Proof.
move=> hL hg hfin.
have [K hK] := hT.
have hImg := (@CurrentFlatLipschitzPushforward.laws R h2 n n p U U hU hU g
  hImage hLoc T hT).2 K hK.
have hLip : @is_metric_lipschitz_bound R XT XT (smooth_compact_carrier K)
    g L.
  split=> // x y _ _.
  by rewrite !real_norm_metric_distanceE; exact: hg.
exact: (@current_flat_lipschitz_image_mass_bound R h2 n n p U U hU hU g
  hImage hLoc K T _ L hK hfin hImg hLip).
Qed.

(** Source for [integral_approximation_boundary_step]: Federer 4.2.20,
    p. 417: 4.2.19 applied "first with R_1 = dT to obtain S_1 in I_m(R^n)
    and a diffeomorphism g_1", for m = j + 1; the hypothesis of 4.2.19
    holds since dT is in I_(m-1)(R^n), and either m - 1 = 0 or
    d dT = 0 is in P_(m-2)(R^n). *)
Lemma integral_approximation_boundary_step (j : nat) (T : C j.+1)
    (delta : R) :
  integral j.+1 T -> 0 < delta ->
  exists (S : C j.+1) (g h : X -> X),
    polyhedral_straightening_conclusions delta (bd j T) S g h.
Proof.
move=> hI hd.
have hB : integral j (bd j T).
  by have [K hK] := hI; exists K; exact: integral_current_boundary_supported.
case: j T hI hB=> [|i] T hI hB.
  exact: (@federer_4_2_19 R h2 n 0%N hU (bd 0%N T) delta hB hd).
have hBB : integral_polyhedral i (bd i (bd i.+1 T)).
  by rewrite current_boundary_squared; exact: integral_polyhedral_union_zero.
have h419 : polyhedral_straightening_4_2_19_statement_positive h2 n i :=
  @federer_4_2_19 R h2 n i.+1.
have [S [g [h [hC _]]]] := h419 hU (bd i.+1 T) delta hB hBB hd.
by exists S, g, h.
Qed.

(** Source for [integral_approximation_zero]: Federer 4.2.20, p. 417, in
    degree 0: "In case m = 0 we take P = T and f = 1_(R^n)"; T is in
    P_0(R^n) because I_0(R^n) = R_0(R^n) = P_0(R^n) (4.1.24, p. 381). *)
Lemma integral_approximation_zero (T : C 0) (eps : R) :
  integral 0 T -> 0 < eps ->
  exists (P : C 0) (f h : X -> X),
    integral_approximation_conclusions eps T P f h.
Proof.
move=> hI heps.
exists T, (fun x => x), (fun x => x); split.
- exact: (rectifiable_zero_polyhedral_union_iff T).1
    (integral_current_is_rectifiable hI).
- by apply: euclidean_closed_support_tube_includes; exact: ltW.
- exact: polyhedral_straightening_identity_diffeomorphism.
- move=> hIm hLoc hT.
  rewrite (@current_flat_lipschitz_identity_pushforward R h2 n 0 U hU hIm
    hLoc T hT) subrr.
  by rewrite /current_normal_mass /= current_mass_zero lee_fin ltW.
- move=> x y; exact: polyhedral_straightening_identity_lipschitz (ltW heps).
- move=> x y; exact: polyhedral_straightening_identity_lipschitz (ltW heps).
- by move=> x; rewrite subrr (real_seminorm_zero hNX.1) ltW.
- by [].
Qed.

(** Source for [integral_approximation_positive]: Federer 4.2.20,
    p. 417, in degree m = j + 1: "we choose a positive number delta ...
    and apply 4.2.19 twice, first with R_1 = dT to obtain S_1 in I_m(R^n)
    and a diffeomorphism g_1 such that d(g_1# T - S_1) = g_1# dT - dS_1 in
    P_(m-1)(R^n), second with R_2 = g_1# T - S_1 to obtain S_2 in
    I_(m+1)(R^n) and a diffeomorphism g_2 such that
    P = g_2#(g_1# T - S_1) - dS_2 in P_m(R^n).  Letting f = g_2 o g_1 we
    conclude N(P - f# T) <= N(g_2# S_1) + N(S_2) <= (1 + delta)^m delta
    + delta <= eps." *)
Lemma integral_approximation_positive (j : nat) (T : C j.+1) (eps : R) :
  integral j.+1 T -> 0 < eps ->
  exists (P : C j.+1) (f h : X -> X),
    integral_approximation_conclusions eps T P f h.
Proof.
move=> hI heps.
have [delta [hd0 hdN hd2 hdd]] := integral_approximation_parameter j heps.
have hde : delta <= eps by clear -hd0 hdd; lra.
have hdd' : delta + delta <= eps by clear -hdd; lra.
have h1d : 0 < 1 + delta by clear -hd0; lra.
have [S1 [g1 [k1 hC1]]] := integral_approximation_boundary_step hI hd0.
have hL1 : @is_locally_metric_lipschitz R XT XT U g1 :=
  straightening_lipschitz_local h1d (polyhedral_straightening_lipschitz hC1).
have [hTF _] := normal_current_is_flat_finite_mass
  (integral_current_is_normal hI).
have hBTF : flat j (bd j T) := flat_current_boundary hTF.
pose G1 := Push j.+1 g1 hL1 T hTF.
have hG1F : flat j.+1 G1 := proj1 (@CurrentFlatLipschitzPushforward.laws R
  h2 n n j.+1 U U hU hU g1 hImage hL1 T hTF).
have hG1I : integral j.+1 G1 :=
  @polyhedral_straightening_push_integral R h2 n j hU g1 hImage hL1 T hTF hI.
have hS1I : integral j.+1 S1 := polyhedral_straightening_integral hC1.
have hS1N := integral_current_is_normal hS1I.
have [hS1F hS1M] := normal_current_is_flat_finite_mass hS1N.
have [hBS1F hBS1M] :=
  normal_current_is_flat_finite_mass (normal_current_boundary hS1N).
pose R2 := G1 - S1.
have hR2I : integral j.+1 R2.
  apply: (subgroup_mul (@integral_current_union_subgroup R h2 n j.+1 U hU))
    hG1I _.
  exact: (subgroup_inv (@integral_current_union_subgroup R h2 n j.+1 U hU)).
have hR2F : flat j.+1 R2 :=
  (normal_current_is_flat_finite_mass (integral_current_is_normal hR2I)).1.
have hR2P : integral_polyhedral j (bd j R2).
  rewrite /R2 linearB /= /G1 (@current_flat_lipschitz_pushforward_boundary R h2
    n n j U U hU hU g1 hImage hL1 T hTF hBTF).
  exact: (polyhedral_straightening_polyhedral hC1 hImage hL1 hBTF).
have hR2spt : spt j.+1 R2 `<=` tube (spt j.+1 T) delta.
  move=> x hx.
  have e : R2 = (-1) *: S1 + G1 by rewrite /R2 scaleN1r addrC.
  rewrite e in hx.
  case: (@current_support_linear_union R h2 n j.+1 U hU (-1) S1 G1 x hx)
    => [hx1|hx1].
    apply: (euclidean_closed_support_tube_mono
      (@current_boundary_support_subset R h2 n j U hU T) (lexx delta)).
    exact: polyhedral_straightening_support hC1 x hx1.
  apply: (integral_approximation_image_tube
    (polyhedral_straightening_displacement hC1)).
  exact: (@current_flat_lipschitz_pushforward_support R h2 n n j.+1 U U hU hU
    g1 hImage hL1 T hTF x hx1).
have h419 : polyhedral_straightening_4_2_19_statement_positive h2 n j :=
  @federer_4_2_19 R h2 n j.+1.
have [S2 [g2 [k2 [hC2 _]]]] := h419 hU R2 delta hR2I hR2P hd0.
have hL2 : @is_locally_metric_lipschitz R XT XT U g2 :=
  straightening_lipschitz_local h1d (polyhedral_straightening_lipschitz hC2).
have hS2N := integral_current_is_normal (polyhedral_straightening_integral hC2).
have hS2M := (normal_current_is_flat_finite_mass hS2N).2.
have hBS2M :=
  (normal_current_is_flat_finite_mass (normal_current_boundary hS2N)).2.
pose P := Push j.+1 g2 hL2 R2 hR2F - bd j.+1 S2.
exists P, (fun x => g2 (g1 x)), (fun z => k1 (k2 z)); split.
- exact: (polyhedral_straightening_polyhedral hC2 hImage hL2 hR2F).
- move=> x hx.
  have e : P = (-1) *: bd j.+1 S2 + Push j.+1 g2 hL2 R2 hR2F.
    by rewrite /P scaleN1r addrC.
  rewrite e in hx.
  have hx2 : tube (spt j.+1 R2) delta x.
    case: (@current_support_linear_union R h2 n j.+1 U hU (-1) _ _ x hx)
      => [hx1|hx1].
      exact: polyhedral_straightening_support hC2 x
        (@current_boundary_support_subset R h2 n j.+1 U hU S2 x hx1).
    apply: (integral_approximation_image_tube
      (polyhedral_straightening_displacement hC2)).
    exact: (@current_flat_lipschitz_pushforward_support R h2 n n j.+1 U U hU
      hU g2 hImage hL2 R2 hR2F x hx1).
  have hx3 := euclidean_closed_support_tube_mono hR2spt (lexx delta) hx2.
  have hx4 := @euclidean_closed_support_tube_nested R n (spt j.+1 T) delta
    delta x hx3.
  exact: (euclidean_closed_support_tube_mono
    (fun y (hy : spt j.+1 T y) => hy) hdd' hx4).
- exact: norm_diffeomorphism_composition
    (polyhedral_straightening_diffeomorphism hC1)
    (polyhedral_straightening_diffeomorphism hC2).
- move=> hIm hLoc hTf.
  have hPf : @CurrentFlatLipschitzPushforward.value R h2 n n j.+1 U U hU hU
      (fun x => g2 (g1 x)) hIm hLoc T hTf = Push j.+1 g2 hL2 G1 hG1F.
    have -> : hTf = hTF := Prop_irrelevance _ _.
    have hComp := @current_flat_lipschitz_pushforward_composition R h2 n n n
      j.+1 U U U hU hU hU g1 g2 hImage hImage hL1 hL2 T hTF.
    apply: eq_trans (eq_trans _ hComp) _.
      exact: current_flat_lipschitz_support_agreement.
    exact: current_flat_lipschitz_pushforward_proof_independent.
  have hSub := @current_flat_lipschitz_pushforward_subtract R h2 n n j.+1 U U
    hU hU g2 hImage hL2 G1 S1 hG1F hS1F hR2F.
  have eD : P - @CurrentFlatLipschitzPushforward.value R h2 n n j.+1 U U hU
      hU (fun x => g2 (g1 x)) hIm hLoc T hTf =
      - (Push j.+1 g2 hL2 S1 hS1F + bd j.+1 S2).
    rewrite hPf /P /R2 hSub.
    move: (Push j.+1 g2 hL2 G1 hG1F) (Push j.+1 g2 hL2 S1 hS1F)
      (bd j.+1 S2)=> A Y Z.
    by rewrite opprD addrAC [A - Y]addrC addrK.
  have eN : forall W : C j.+1, N j.+1 W = (M j.+1 W + M j (bd j W))%E :=
    fun W => erefl.
  rewrite eD eN linearN /= !current_mass_negate linearD /=.
  rewrite current_boundary_squared addr0
    (@current_flat_lipschitz_pushforward_boundary R h2 n n j U U hU hU g2
      hImage hL2 S1 hS1F hBS1F).
  have [s1 [hs1 eS1]] := current_finite_mass_value hS1M.
  have [b1 [hb1 eB1]] := current_finite_mass_value hBS1M.
  have [s2 [hs2 eS2]] := current_finite_mass_value hS2M.
  have [z2 [hz2 eZ2]] := current_finite_mass_value hBS2M.
  have hN1 : s1 + b1 < delta.
    have := polyhedral_straightening_normal_mass hC1.
    by rewrite eS1 eB1 -EFinD lte_fin.
  have hN2 : s2 + z2 < delta.
    have := polyhedral_straightening_normal_mass hC2.
    by rewrite eS2 eZ2 -EFinD lte_fin.
  have hY : (M j.+1 (Push j.+1 g2 hL2 S1 hS1F) <=
      ((1 + delta) ^+ j.+1 * s1)%:E)%E.
    have := integral_approximation_push_mass hL2 hS1F (ltW h1d)
      (polyhedral_straightening_lipschitz hC2) hS1M.
    by rewrite eS1 -EFinM.
  have hV : (M j (Push j g2 hL2 (bd j S1) hBS1F) <=
      ((1 + delta) ^+ j * b1)%:E)%E.
    have := integral_approximation_push_mass hL2 hBS1F (ltW h1d)
      (polyhedral_straightening_lipschitz hC2) hBS1M.
    by rewrite eB1 -EFinM.
  have hZ : (M j.+1 (bd j.+1 S2) <= z2%:E)%E by rewrite eZ2.
  have hW := current_finite_mass_linear_bound 1 hY hZ.
  rewrite scale1r normr1 mul1r in hW.
  apply: le_trans (leeD hW hV) _.
  rewrite -!EFinD lee_fin.
  have hL0 : 0 <= (1 + delta) ^+ j by apply: exprn_ge0; exact: ltW.
  have hL01 : (1 + delta) ^+ j <= (1 + delta) ^+ j.+1.
    by rewrite exprS; clear -hd0 hL0; nra.
  have hL1' : 0 <= (1 + delta) ^+ j.+1 := le_trans hL0 hL01.
  move: ((1 + delta) ^+ j) ((1 + delta) ^+ j.+1) hL0 hL01 hL1' hdN.
  move=> L0 L1 hL0 hL01 hL1' hdN.
  by clear -hs1 hb1 hs2 hz2 hN1 hN2 hL0 hL01 hL1' hdN hd0; nra.
- move=> x y /=.
  apply: le_trans (polyhedral_straightening_lipschitz hC2 (g1 x) (g1 y)) _.
  apply: le_trans (ler_wpM2l (ltW h1d)
    (polyhedral_straightening_lipschitz hC1 x y)) _.
  rewrite mulrA -expr2; apply: ler_wpM2r=> //.
  exact: real_seminorm_nonnegative hNX.1 _.
- move=> x y /=.
  apply: le_trans
    (polyhedral_straightening_inverse_lipschitz hC1 (k2 x) (k2 y)) _.
  apply: le_trans (ler_wpM2l (ltW h1d)
    (polyhedral_straightening_inverse_lipschitz hC2 x y)) _.
  rewrite mulrA -expr2; apply: ler_wpM2r=> //.
  exact: real_seminorm_nonnegative hNX.1 _.
- move=> x /=.
  have e : g2 (g1 x) - x = (g2 (g1 x) - g1 x) + (g1 x - x).
    by rewrite addrA subrK.
  rewrite e; apply: le_trans (real_seminorm_triangle hNX.1 _ _) _.
  apply: le_trans _ hdd'.
  exact: lerD (polyhedral_straightening_displacement hC2 (g1 x))
    (polyhedral_straightening_displacement hC1 x).
- move=> x hx /=.
  have hx1 : g1 x = x.
    apply: (polyhedral_straightening_far hC1)=> a ha.
    apply: le_trans hde (hx a _).
    exact: (@current_boundary_support_subset R h2 n j U hU T a ha).
  have hx2 : g2 x = x.
    apply: (polyhedral_straightening_far hC2)=> b hb.
    exact: integral_approximation_tube_far hdd' hx b (hR2spt b hb).
  by rewrite hx1 hx2.
Qed.
End IntegralApproximationTheorem.

Section IntegralApproximationFinal.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.

(** Source for [federer_4_2_20]: Federer 4.2.20, p. 417 (Approximation
    theorem), in every degree m, with 4.2.19 given by [federer_4_2_19]:
    the case m = 0 is [integral_approximation_zero] and the case m > 0 is
    [integral_approximation_positive]. *)
Theorem federer_4_2_20 (m : nat) :
  integral_approximation_4_2_20_statement h2 n m.
Proof.
move=> hU T eps hI heps.
case: m T hI=> [|j] T hI.
  exact: integral_approximation_zero hI heps.
exact: integral_approximation_positive hI heps.
Qed.
End IntegralApproximationFinal.
