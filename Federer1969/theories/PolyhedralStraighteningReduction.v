(** Federer (1969), 4.2.19, pp. 416-417: reduction of the lemma, in
    degree m = j + 1, to the construction of the diffeomorphism g and the
    chain Psi = sum_(i<=k) Psi_i on p. 416 and in the first lines of
    p. 417.  The construction is recorded as
    [polyhedral_straightening_covering_statement]: for R in I_m(R^n) with
    dR in P_(m-1)(R^n) and delta, kappa > 0 there are g, g^-1 and Psi with
      g a diffeomorphism of class 1 of R^n onto R^n,
      Lip(g) <= 1 + delta, Lip(g^-1) <= 1 + delta, |g(x) - x| <= delta/2,
      g(x) = x for x in spt dR or dist(x, spt R) >= delta,
      Psi in P_m(R^n), spt Psi c {x : dist(x, spt R) <= delta/2} and
      M(g# R - Psi) < kappa.
    Federer obtains these with Lip(g), Lip(g^-1) <= t^-1 < 1 + delta,
    |g(x) - x| <= 2 r_i < delta/2 on B(b_i, r_i), spt Psi_i c B(b_i, r_i)
    with b_i in spt R, and M(T) < 3 (t^-m - 1) M(R) for T = g# R - Psi.
    The last step of the proof ([polyhedral_straightening_final_step],
    with kappa = delta / (2 (1 + gamma))) then gives 4.2.19. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormDiffeomorphismUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  InnerMetric GrassmannAbbreviations EuclideanInnerProduct LipschitzUP
  LipschitzBasic CurrentSpaces CurrentBoundary CurrentMassSealed
  CurrentMassBasic FlatCurrentsUP NormalCurrentsUP IntegralCurrentClassesUP
  IntegralCurrentUnionInclusions PolyhedralCurrentUnion
  CurrentSupportLinearUnion VectorSetSum VectorSetSumLaws
  EuclideanClosedSupportTube CurrentFlatLipschitzPushforwardSealed
  CurrentFlatLipschitzPushforwardBasic DeformationTheoremStatement
  PolyhedralStraighteningStatement PolyhedralStraighteningFinal.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PolyhedralStraighteningCovering.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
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
Local Notation integral_polyhedral p T :=
  (@is_integral_polyhedral_current R h2 n p U hU T).
Local Notation tube := (@euclidean_closed_support_tube R n).

(** Source for [polyhedral_straightening_covering_conclusions]: the
    properties of g and Psi = sum_(i<=k) Psi_i obtained in the proof of
    Federer 4.2.19, pp. 416-417, for R = T in I_m(R^n), m = j + 1, with
    delta > 0 and the bound kappa for M(g# R - Psi). *)
Record polyhedral_straightening_covering_conclusions (j : nat)
    (delta kappa : R) (T : C j.+1) (g h : X -> X) (Psi : C j.+1) : Prop := {
  (** Source for [straightening_covering_diffeomorphism]: g = h_1 o ... o
      h_k is a diffeomorphism of class 1 of R^n onto R^n with inverse h,
      Federer 4.2.19, p. 417. *)
  straightening_covering_diffeomorphism :
    is_norm_diffeomorphism hNX hNX U U g h 1;
  (** Source for [straightening_covering_lipschitz]: Lip(g) <= t^-1 <=
      1 + delta, Federer 4.2.19, pp. 416-417. *)
  straightening_covering_lipschitz :
    forall x y, NX (g x - g y) <= (1 + delta) * NX (x - y);
  (** Source for [straightening_covering_inverse_lipschitz]: Lip(g^-1)
      <= t^-1 <= 1 + delta, Federer 4.2.19, pp. 416-417. *)
  straightening_covering_inverse_lipschitz :
    forall x y, NX (h x - h y) <= (1 + delta) * NX (x - y);
  (** Source for [straightening_covering_displacement]: |g(x) - x| <=
      2 r_i < delta/2, Federer 4.2.19, p. 416 (4 r_i < delta). *)
  straightening_covering_displacement : forall x, NX (g x - x) <= delta / 2;
  (** Source for [straightening_covering_boundary_fixed]: g(x) = x for x
      in spt dR, since B(b_i, r_i) c R^n ~ spt dR, Federer 4.2.19,
      p. 416. *)
  straightening_covering_boundary_fixed :
    forall x, spt j (bd j T) x -> g x = x;
  (** Source for [straightening_covering_far]: g(x) = x if dist(x, spt R)
      >= delta, Federer 4.2.19, p. 416. *)
  straightening_covering_far :
    forall x, (forall a, spt j.+1 T a -> delta <= NX (x - a)) -> g x = x;
  (** Source for [straightening_covering_polyhedral]: Psi = sum_(i<=k)
      Psi_i is in P_m(R^n), Federer 4.2.19, pp. 416-417. *)
  straightening_covering_polyhedral : integral_polyhedral j.+1 Psi;
  (** Source for [straightening_covering_support]: spt Psi_i c
      B(b_i, r_i) with b_i in spt R and r_i < delta/4, Federer 4.2.19,
      p. 416. *)
  straightening_covering_support :
    spt j.+1 Psi `<=` tube (spt j.+1 T) (delta / 2);
  (** Source for [straightening_covering_mass]: M(g# R - Psi) = M(T) <
      kappa, Federer 4.2.19, p. 417 (M(T) < 3 (t^-m - 1) M(R)). *)
  straightening_covering_mass :
    forall (hImage : forall x, U x -> U (g x))
      (hLocal : @is_locally_metric_lipschitz R XT XT U g)
      (hT : flat j.+1 T),
    (M j.+1 (@CurrentFlatLipschitzPushforward.value R h2 n n j.+1 U U hU hU
      g hImage hLocal T hT - Psi) < kappa%:E)%E
}.
End PolyhedralStraighteningCovering.

Section PolyhedralStraighteningReduction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation U := (fun _ : X => True).
Local Notation C hU p := (@current_space R h2 n U hU p).
Local Notation bd hU j T := (@current_boundary R h2 n j U hU T).
Local Notation integral hU p T := (@is_integral_current R h2 n U hU p T).
Local Notation integral_polyhedral hU p T :=
  (@is_integral_polyhedral_current R h2 n p U hU T).

(** Source for [polyhedral_straightening_covering_statement]: the
    construction of g and Psi in the proof of Federer 4.2.19, p. 416 and
    p. 417, lines 1-6, for R in I_m(R^n), m = j + 1, with dR in
    P_(m-1)(R^n), delta > 0 and any bound kappa > 0 for M(g# R - Psi). *)
Definition polyhedral_straightening_covering_statement (j : nat) : Prop :=
  forall (hU : forall x : X, U x -> norm_domain_interior NX U x)
    (T : C hU j.+1) (delta kappa : R),
  integral hU j.+1 T -> integral_polyhedral hU j (bd hU j T) ->
  0 < delta -> 0 < kappa ->
  exists (g h : X -> X) (Psi : C hU j.+1),
    polyhedral_straightening_covering_conclusions delta kappa T g h Psi.

(** Source for [polyhedral_straightening_of_covering]: Federer 4.2.19,
    pp. 415-417, in degree m = j + 1: the construction of g and Psi
    (p. 416) and the final application of 4.2.9 (p. 417) give the
    lemma. *)
Theorem polyhedral_straightening_of_covering (j : nat) :
  deformation_theorem_4_2_9_statement h2 n j.+1 ->
  polyhedral_straightening_covering_statement j ->
  polyhedral_straightening_4_2_19_statement h2 n j.+1.
Proof.
move=> hDef hCov hU T delta hI hB hdelta.
have [gg [hg0 hgE]] : exists gg : R,
    0 <= gg /\ @deformation_theorem_constant R n j.+1 = gg.
  exists (@deformation_theorem_constant R n j.+1); split=> //.
  by rewrite /deformation_theorem_constant mulr_ge0 ?exprn_ge0 ?ler0n.
have hg1 : 0 < 2 * (1 + gg) by rewrite mulr_gt0 // ltr_wpDr.
have hk : 0 < delta / (2 * (1 + gg)) by rewrite divr_gt0.
have [g [h [Psi hC]]] := hCov hU T delta (delta / (2 * (1 + gg))) hI hB
  hdelta hk.
case: hC=> hD hL hLi hDisp hBfix hFar hPsi hSptPsi hMass.
have hd1 : 0 < 1 + delta by rewrite ltr_wpDr // ltW.
have hLocal : @is_locally_metric_lipschitz R XT XT U g.
  apply: metric_lipschitz_is_local; exists (1 + delta); split=> //.
  split=> [|x y _ _]; first exact: ltW.
  by rewrite !real_norm_metric_distanceE; exact: hL.
pose hImage : forall x, U x -> U (g x) := fun _ _ => Logic.I.
have hT : @is_flat_current R h2 n j.+1 U hU T :=
  (normal_current_is_flat_finite_mass (integral_current_is_normal hI)).1.
set G := @CurrentFlatLipschitzPushforward.value R h2 n n j.+1 U U hU hU g
  hImage hLocal T hT.
have hSpt : @current_support R h2 n U hU j.+1 (G - Psi) `<=`
    @euclidean_closed_support_tube R n
      (@current_support R h2 n U hU j.+1 T) (delta / 2).
  move=> x hx.
  have hx' : @current_support R h2 n U hU j.+1 ((-1) *: Psi + G) x.
    by rewrite scaleN1r addrC.
  case: (current_support_linear_union hx')=> [hP|hG]; first exact: hSptPsi.
  have [y hy <-] := current_flat_lipschitz_pushforward_support hG.
  rewrite /euclidean_closed_support_tube -[g y](subrK y) addrC.
  exact: vector_set_sum_contains hy (hDisp y).
have hSm : ((1 + @deformation_theorem_constant R n j.+1)%:E *
    @CurrentMass.value R h2 n j.+1 U hU (G - Psi) < (delta / 2)%:E)%E.
  have hM := hMass hImage hLocal hT; rewrite -/G in hM.
  have [c [hc0 hc]] := current_finite_mass_value (lt_trans hM (ltry _)).
  rewrite hc hgE -EFinM lte_fin; rewrite hc lte_fin in hM.
  have h1g : 0 < 1 + gg by rewrite ltr_wpDr.
  rewrite -(ltr_pM2l h1g) in hM.
  apply: lt_le_trans hM _.
  rewrite le_eqVlt; apply/orP; left; apply/eqP; field.
  by rewrite gt_eqF.
have [S [hSI hSP hSN hSS]] := @polyhedral_straightening_final_step R h2 n j
  hU hDef T Psi g delta hImage hLocal hT hI hB hdelta hPsi hBfix hSpt hSm.
exists S, g, h; split=> //; split=> //.
- move=> hImage' hLocal' hT'.
  have -> : hImage' = hImage := Prop_irrelevance _ _.
  have -> : hLocal' = hLocal := Prop_irrelevance _ _.
  by have -> : hT' = hT := Prop_irrelevance _ _.
- move=> x; apply: le_trans (hDisp x) _.
  by rewrite ler_pdivrMr // ler_peMr // ?ler1n // ltW.
Qed.
End PolyhedralStraighteningReduction.
