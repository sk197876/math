(** Federer (1969), 4.2.19, p. 417, last step of the proof: "Applying
    4.2.9 with a number eps such that 0 < 2 n eps < delta/2,
    2 gamma eps N(T) < delta/2, we obtain ... g# R - dS = P + Q +
    sum_(i<=k) Psi_i in P_m(R^n), N(S) <= M(S) + M(Q) + M(P) + M(T) <=
    2 gamma eps N(T) + 2 gamma M(T) < delta."  Here T = g# R - Psi with
    Psi = sum_(i<=k) Psi_i; the conclusions (1), (2), (4), (6) and the
    integral form of (8) of 4.2.9 are used, in degree m = j + 1.  The
    smallness of M(T) is assumed in the form (1 + gamma) M(T) < delta/2,
    which is what the estimate uses (the printed 2 gamma M(T) bounds
    (1 + gamma) M(T) when gamma >= 1). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness InnerMetric
  GrassmannAbbreviations EuclideanInnerProduct AffineMaps LipschitzUP
  TopologicalGroupUP SmoothCompactSet CurrentSpaces CurrentBoundary
  CurrentMassSealed CurrentMassBasic CurrentMassFiniteAlgebra
  CurrentFiniteMassTriangle CurrentSliceFlatLength FlatCurrentsUP
  CurrentLocallyFlatBoundary NormalCurrentsUP NormalCurrentBoundary
  IntegralCurrentClassesUP IntegralCurrentUnionInclusions
  IntegralCurrentUnionGroups PolyhedralCurrentAlgebra PolyhedralCurrentUnion
  PolyhedralCurrentBoundary RectifiableCurrentApproximationUP
  RectifiableCurrentPushforward CurrentLipschitzCompactImage
  VectorSetSum VectorSetSumLaws EuclideanClosedSupportTube
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentFlatLipschitzPushforwardBoundary CurrentFlatIdentityPushforward
  CurrentFlatLipschitzSupportAgreement FlatBoxRigidityBox
  DeformationTheoremStatement IntegralIsoperimetricClosure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PolyhedralStraighteningTube.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation tube := (@euclidean_closed_support_tube R n).

(** Source for [polyhedral_straightening_tube_tube]: supporting lemma;
    {x : dist(x, {y : dist(y, A) <= r}) <= s} is contained in
    {x : dist(x, A) <= r + s}, by the triangle inequality; used for
    spt S in Federer 4.2.19, p. 417. *)
Lemma polyhedral_straightening_tube_tube (A : set X) (r s : R) :
  tube (tube A r) s `<=` tube A (r + s).
Proof.
rewrite /euclidean_closed_support_tube=> x.
move=> /vector_set_sum_membership [y [w [hy [hw ->]]]].
move: hy=> /vector_set_sum_membership [a [v [ha [hv ->]]]].
rewrite -addrA; apply: vector_set_sum_contains=> //=.
apply: le_trans (real_seminorm_triangle hNX.1 v w) _.
exact: lerD hv hw.
Qed.
End PolyhedralStraighteningTube.

Section PolyhedralStraighteningFinal.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j : nat.
Local Notation m := j.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation U := (fun _ : X => True).
Variable hU : forall x : X, U x -> norm_domain_interior NX U x.
Local Notation C p := (@current_space R h2 n U hU p).
Local Notation M p T := (@CurrentMass.value R h2 n p U hU T).
Local Notation bd p T := (@current_boundary R h2 n p U hU T).
Local Notation spt p T := (@current_support R h2 n U hU p T).
Local Notation flat p T := (@is_flat_current R h2 n p U hU T).
Local Notation normal p T := (@is_normal_current R h2 n U hU p T).
Local Notation integral p T := (@is_integral_current R h2 n U hU p T).
Local Notation integral_polyhedral p T :=
  (@is_integral_polyhedral_current R h2 n p U hU T).
Local Notation tube := (@euclidean_closed_support_tube R n).
Local Notation gamma := (@deformation_theorem_constant R n m).
Local Notation Push p g hImage hLocal T hT :=
  (@CurrentFlatLipschitzPushforward.value R h2 n n p U U hU hU g hImage
    hLocal T hT).

(** Source for [polyhedral_straightening_push_integral]: supporting lemma;
    the image g# T of T in I_m(R^n) under a locally Lipschitzian map g is
    in I_m(R^n), Federer 4.1.24, p. 380 ("f# R_(m,K) is contained in
    R_(m,f(K))") with d g# T = g# dT (4.1.14, p. 371); used for
    T = g# R - Psi in 4.2.19, p. 417. *)
Lemma polyhedral_straightening_push_integral (g : X -> X)
    (hImage : forall x, U x -> U (g x))
    (hLocal : @is_locally_metric_lipschitz R XT XT U g)
    (T : C m) (hT : flat m T) :
  integral m T -> integral m (Push m g hImage hLocal T hT).
Proof.
move=> [K hK].
have [hRP hRB] : @is_rectifiable_current_supported_in R h2 n m U hU K T /\
    @is_rectifiable_current_supported_in R h2 n j U hU K (bd j T) := hK.
have hB : flat j (bd j T) := flat_current_boundary hT.
exists (@current_lipschitz_compact_image R n n U U hU g hImage hLocal K).
split; first exact: rectifiable_current_lipschitz_pushforward hRP.
rewrite (@current_flat_lipschitz_pushforward_boundary R h2 n n j U U hU hU
  g hImage hLocal T hT hB).
exact: rectifiable_current_lipschitz_pushforward hRB.
Qed.

(** Source for [polyhedral_straightening_push_fixed]: supporting lemma;
    g# T = T when g(x) = x for x in spt T, by Federer 4.1.15, p. 372
    (the image depends only on g restricted to spt T); used for
    g# dR = dR in 4.2.19, p. 417. *)
Lemma polyhedral_straightening_push_fixed p (g : X -> X)
    (hImage : forall x, U x -> U (g x))
    (hLocal : @is_locally_metric_lipschitz R XT XT U g)
    (T : C p) (hT : flat p T) :
  (forall x, spt p T x -> g x = x) -> Push p g hImage hLocal T hT = T.
Proof.
move=> hFix.
have hIdLocal := @flat_box_affine_local R n n (fun x => x)
  (linear_affine_map idfun).
rewrite -[RHS](@current_flat_lipschitz_identity_pushforward R h2 n p U hU
  (fun x hx => hx) hIdLocal T hT).
apply: current_flat_lipschitz_support_agreement=> x hx.
exact: hFix x hx.
Qed.

(** Source for [polyhedral_straightening_power_bound]: supporting lemma;
    x/e^(k+1) <= y/e^k implies x <= y e for e > 0, the conversion of the
    mass estimates of 4.2.9(2), p. 406, into the form used in Federer
    4.2.19, p. 417. *)
Lemma polyhedral_straightening_power_bound (x y e : R) (k : nat) :
  0 < e -> x * (e ^+ k.+1)^-1 <= y * (e ^+ k)^-1 -> x <= y * e.
Proof.
move=> he h.
have hk : 0 < e ^+ k.+1 by rewrite exprn_gt0.
rewrite -(ler_pM2r hk) mulfVK ?gt_eqF // in h.
apply: le_trans h _; rewrite le_eqVlt; apply/orP; left; apply/eqP.
rewrite exprS; field.
by rewrite ?mulf_neq0 ?expf_neq0 ?gt_eqF.
Qed.

(** Source for [polyhedral_straightening_final_step]: Federer 4.2.19,
    p. 417: with T = g# R - Psi, Psi in P_m(R^n), dR in P_(m-1)(R^n),
    g(x) = x on spt dR, spt T c {x : dist(x, spt R) <= delta/2} and
    (1 + gamma) M(T) < delta/2, 4.2.9 (applied with 0 < 2 n eps <= delta/2
    and 2 gamma eps N(T) < delta/2) gives S in I_(m+1)(R^n) with
    g# R - dS = P + Q + Psi in P_m(R^n), N(S) < delta and
    spt S c {x : dist(x, spt R) <= delta}. *)
Theorem polyhedral_straightening_final_step
    (hDef : deformation_theorem_4_2_9_statement h2 n m)
    (T0 Psi : C m) (g : X -> X) (delta : R)
    (hImage : forall x, U x -> U (g x))
    (hLocal : @is_locally_metric_lipschitz R XT XT U g)
    (hT0 : flat m T0) :
  integral m T0 -> integral_polyhedral j (bd j T0) -> 0 < delta ->
  integral_polyhedral m Psi ->
  (forall x, spt j (bd j T0) x -> g x = x) ->
  spt m (Push m g hImage hLocal T0 hT0 - Psi) `<=`
    tube (spt m T0) (delta / 2) ->
  ((1 + gamma)%:E * M m (Push m g hImage hLocal T0 hT0 - Psi) <
    (delta / 2)%:E)%E ->
  exists S : C m.+1, [/\ integral m.+1 S,
    integral_polyhedral m (Push m g hImage hLocal T0 hT0 - bd m S),
    (M m.+1 S + M m (bd m S) < delta%:E)%E &
    spt m.+1 S `<=` tube (spt m T0) delta].
Proof.
move=> hI0 hB0 hdelta hPsi hFix hSpt hSmall.
set G := Push m g hImage hLocal T0 hT0 in hSpt hSmall *.
have hGI : integral m G :=
  @polyhedral_straightening_push_integral g hImage hLocal T0 hT0 hI0.
have hPsiI : integral m Psi := integral_polyhedral_current_is_integral hPsi.
set T := G - Psi in hSpt hSmall *.
have hTI : integral m T.
  apply: (subgroup_mul (@integral_current_union_subgroup R h2 n m U hU)) hGI _.
  exact: (subgroup_inv (@integral_current_union_subgroup R h2 n m U hU)).
have hTN : normal m T := integral_current_is_normal hTI.
have hB0F : flat j (bd j T0) := flat_current_boundary hT0.
have hdG : bd j G = bd j T0.
  rewrite /G (@current_flat_lipschitz_pushforward_boundary R h2 n n j U U hU
    hU g hImage hLocal T0 hT0 hB0F).
  exact: polyhedral_straightening_push_fixed.
have hdTP : integral_polyhedral j (bd j T).
  rewrite /T linearB /= hdG; apply: integral_polyhedral_union_add hB0 _.
  apply: integral_polyhedral_union_negate.
  have [K hK] := hPsi; exists K.
  exact: integral_polyhedral_current_boundary_supported hK.
have [hTF hTM] := normal_current_is_flat_finite_mass hTN.
have [a [ha0 hTa]] := current_finite_mass_value hTM.
have hBN := normal_current_boundary hTN.
have [b [hb0 hBb]] := current_finite_mass_value
  (normal_current_is_flat_finite_mass hBN).2.
have [gg [hg0 hgE]] : exists gg : R, 0 <= gg /\ gamma = gg.
  exists gamma; split=> //.
  by rewrite /deformation_theorem_constant mulr_ge0 ?exprn_ge0 ?ler0n.
have [eps [heps hepsN hepsG]] : exists eps : R,
    [/\ 0 < eps, 2 * n%:R * eps <= delta / 2 &
      2 * eps * (gg * (a + b)) < delta / 2].
  have hc : 0 <= gg * (a + b) by rewrite mulr_ge0 // addr_ge0.
  move: (gg * (a + b)) hc=> c hc.
  have hN : 0 <= n%:R :> R by rewrite ler0n.
  move: (n%:R : R) hN=> N hN.
  have hw : 0 < 4 * N + 4 * c + 1 by lra.
  exists (delta / (4 * N + 4 * c + 1)).
  have he : 0 < delta / (4 * N + 4 * c + 1) by rewrite divr_gt0.
  have hE : delta / (4 * N + 4 * c + 1) * (4 * N + 4 * c + 1) = delta.
    by rewrite divfK // gt_eqF.
  move: (delta / (4 * N + 4 * c + 1)) he hE=> e he hE.
  by split=> //; clear -hE he hN hc; nra.
have [P [Q [S hC]]] := hDef hU T eps hTN heps.
case: hC=> [[hPN hQN hSN] hdec [hmP _ hmQ hmS] [hsup _] _ hint _ [_ hpQ] _].
have [hPI _ hSI] := hint hTI.
have hQP := hpQ hdTP.
exists S; split=> //.
- have -> : G - bd m S = P + Q + Psi.
    apply/eqP; rewrite subr_eq; apply/eqP.
    have hGT : G = T + Psi by rewrite /T subrK.
    by rewrite hGT hdec addrAC.
  apply: integral_polyhedral_union_add hPsi.
  exact: integral_polyhedral_union_add hPI hQP.
- have [hPF hPM] := normal_current_is_flat_finite_mass hPN.
  have [hQF hQM] := normal_current_is_flat_finite_mass hQN.
  have [hSF hSM] := normal_current_is_flat_finite_mass hSN.
  have [p [hp0 hPp]] := current_finite_mass_value hPM.
  have [q [hq0 hQq]] := current_finite_mass_value hQM.
  have [s [hs0 hSs]] := current_finite_mass_value hSM.
  have [s1 [hs10 hS1]] := current_finite_mass_value
    (normal_current_is_flat_finite_mass (normal_current_boundary hSN)).2.
  have hdS : bd m S = T - (P + Q) by rewrite hdec [P + Q + _]addrC addrK.
  have hPQ : (M m (P + Q) <= (p + q)%:E)%E.
    by rewrite EFinD -hPp -hQq; exact: current_finite_mass_triangle.
  have hPQf : (M m (- (P + Q)) < +oo)%E.
    by rewrite current_mass_negate; exact: le_lt_trans hPQ (ltry _).
  have hs1 : s1 <= a + (p + q).
    rewrite -lee_fin -hS1 hdS EFinD -hTa.
    apply: le_trans (current_finite_mass_triangle hTM hPQf) _.
    by rewrite current_mass_negate; exact: leeD2l hPQ.
  have hs : s <= gg * a * eps.
    move: hmS; rewrite hSs hTa hgE -!EFinM lee_fin mulrA.
    exact: polyhedral_straightening_power_bound.
  have hq : q <= gg * b * eps.
    move: hmQ; rewrite hQq hBb hgE -!EFinM lee_fin mulrA.
    exact: polyhedral_straightening_power_bound.
  have hp : p <= gg * (a + b * eps).
    move: hmP; rewrite hPp hTa hBb hgE -!EFinM -?EFinD -?EFinM lee_fin.
    have hk : 0 < eps ^+ m by rewrite exprn_gt0.
    rewrite -(ler_pM2r hk) mulfVK ?gt_eqF //; move=> hmP.
    apply: le_trans hmP _; rewrite le_eqVlt; apply/orP; left; apply/eqP.
    rewrite exprS; field.
    by rewrite ?mulf_neq0 ?expf_neq0 ?gt_eqF.
  move: hSmall; rewrite hTa hgE -EFinM lte_fin=> hSmall.
  have hgae : 0 <= gg * a * eps by rewrite !mulr_ge0 // ltW.
  rewrite hSs hS1 -EFinD lte_fin.
  by clear -hs1 hs hq hp hSmall hepsG hgae hg0 ha0 hb0 heps; nra.
- move=> x hx.
  have h1 := isoperimetric_tube_monotone hSpt hepsN (hsup x (or_intror hx)).
  have h3 := polyhedral_straightening_tube_tube h1.
  by rewrite (splitr delta).
Qed.
End PolyhedralStraighteningFinal.
