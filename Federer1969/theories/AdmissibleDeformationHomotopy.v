(** Federer (1969), 4.2.2, pp. 397-398: the homotopy formula
      g_{#u}T - f_{#u}T = d[H_u(f,g)T] + H_u(f,g)(dT)    if m > 0,
      g_{#u}T - f_{#u}T = d[H_u(f,g)T]                  if m = 0,
    for u admissible maps f, g into R^k and an m dimensional
    u admissible current T.  Following Federer, for r > 0 the homotopy
    formula of 4.1.14 applied to T restricted to U_r gives
      d h#([0,1] x (T restricted to U_r))
        = g#(T restricted to U_r) - f#(T restricted to U_r)
          - h#([0,1] x ((dT) restricted to U_r)) + h#([0,1] x <T,u,r+>)
    (AdmissibleDeformationHomotopyImage.v), with
      M h#([0,1] x <T,u,r+>) <= xi r^(1-m) M<T,u,r+>.
    Along radii r_L -> 0+ with r_L^(1-m) M<T,u,r_L+> -> 0
    (lim inf_{r -> 0+} r^(1-m) M<T,u,r+> = 0) the right side tends in
    mass to g_{#u}T - f_{#u}T - H_u(f,g)(dT), while the left side tends
    weakly to d[H_u(f,g)T], because the boundary commutes with weak
    limits.  The degree is written m = j + 1 in the positive case; the
    chain H_u(f,g)T has degree 1 + m, so its boundary has degree m. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology ring lra.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct NormOpenDomainLaws SmoothCompactSet
  ArchimedeanReciprocal CurrentDomain CurrentSpaces CurrentBoundary
  CurrentIntegrationCriterion NormalisedCurrentSealed CurrentMassSealed
  CurrentMassBasic NormalCurrentsUP FlatCurrentsUP IntegralCurrentInclusions
  CurrentMeasurableRestriction CurrentSlicesUP CurrentSliceFlatLength
  CurrentWeakSequenceLimit CurrentWeakLimitOperations
  CurrentMassWeakConvergence MeasureAlmostUP MeasureAlmostBasic
  LebesgueScalarMeasure AdmissibleDeformationUP AdmissibleDeformationImage
  AdmissibleDeformationLimit AdmissibleDeformationSuperlevel
  AdmissibleDeformationPushforwardValue AdmissibleDeformationSlice
  AdmissibleDeformationSliceRadii AdmissibleDeformationChainImage
  AdmissibleDeformationChainLimit AdmissibleDeformationChainValue
  AdmissibleDeformationCurrentFacts AdmissibleDeformationHomotopyImage.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section AdmissibleDeformationHomotopy.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R k).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R k)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation FullY := (fun _ : Y => True).
Local Notation hFullY :=
  (fun (y : Y) (_ : True) => norm_full_domain_interior NY y).
Local Notation C := (fun p => @current_space R h2 n Full hFull p).
Local Notation D := (fun p => @current_space R h2 k FullY hFullY p).
Local Notation M := (fun p => @CurrentMass.value R h2 n p Full hFull).
Local Notation MY := (fun p => @CurrentMass.value R h2 k p FullY hFullY).
Variable u : X -> R.
Hypothesis hu : is_admissible_weight u.
Local Notation hc := (@admissible_weight_continuous R n u hu).
Local Notation U r := (@current_slice_strict_superlevel R n Full u r).
Variables f g : X -> Y.
Hypothesis hf : is_admissible_function u f.
Hypothesis hg : is_admissible_function u g.
Local Notation imagef := (@admissible_image R h2 n k u hu f hf).
Local Notation imageg := (@admissible_image R h2 n k u hu g hg).
Local Notation chain := (@admissible_chain_image R h2 n k u hu f g hf hg).

(** Source for [admissible_homotopy_interchange]: the group identity
    (A - B) - (a - b) = (A - a) - (B - b), used to compare the terms of
    the homotopy formula in Federer 4.2.2, p. 398. *)
Let admissible_homotopy_interchange (V : zmodType) (A a B b : V) :
  (A - B) - (a - b) = (A - a) - (B - b).
Proof. by rewrite !opprD !opprK addrACA. Qed.

(** Source for [admissible_homotopy_shift]: the group identity
    (A - B - E) - (a - b - e + s)
      = (A - a) - (B - b) - (E - e) - s,
    used to compare the terms of the homotopy formula in Federer 4.2.2,
    p. 398. *)
Let admissible_homotopy_shift (V : zmodType) (A a B b E e s : V) :
  (A - B - E) - (a - b - e + s) = (A - a) - (B - b) - (E - e) - s.
Proof.
by rewrite opprD addrA (admissible_homotopy_interchange (A - B))
  (admissible_homotopy_interchange A).
Qed.

(** Source for [admissible_homotopy_radii_sequence]: if r_L -> 0+ then
    a mass limit lim_{r -> 0+} G(r) is the mass limit of the sequence
    G(r_L), Federer 4.2.2, p. 397. *)
Let admissible_homotopy_radii_sequence p (rs : nat -> R)
    (hrs : forall L, 0 < rs L /\ rs L < L.+1%:R^-1)
    (G : R -> D p) (S : D p) :
  is_admissible_limit G S ->
  forall e : R, 0 < e -> exists i, forall L, (i <= L)%N ->
    (MY p (S - G (rs L))%R < e%:E)%E.
Proof.
move=> hG e he.
have he2 : 0 < e / 2 by rewrite divr_gt0 ?ltr0n.
have [d [hd hGd]] := hG _ he2.
have [i hi] := real_reciprocal_below hd.
exists i=> L hiL.
have [hr0 hr1] := hrs L.
have hrd : rs L < d.
  apply: lt_trans hr1 (le_lt_trans _ hi).
  by rewrite lef_pV2 ?posrE ?ltr0n // ler_nat ltnS.
apply: le_lt_trans (hGd _ hr0 hrd) _.
by rewrite lte_fin ltr_pdivrMr ?ltr0n // ltr_pMr ?ltr1n.
Qed.

(** Source for [admissible_homotopy_mass_split]: the mass of a
    difference of two currents is at most the sum of their masses,
    Federer 4.1.7, p. 358, used in 4.2.2, p. 398. *)
Let admissible_homotopy_mass_split p (A B : D p) :
  (MY p (A - B)%R <= MY p A + MY p B)%E.
Proof.
apply: le_trans (admissible_mass_triangle _ _) _.
by rewrite current_mass_negate.
Qed.

Section Positive.
Variable j : nat.
Local Notation bd := (@current_boundary R h2 n j Full hFull).
Local Notation bdY := (@current_boundary R h2 k j.+1 FullY hFullY).
Variable T : C j.+1.
Hypothesis hT : is_admissible_degree_current u T.
Hypothesis hB : is_admissible_degree_current u (bd T).
Local Notation Tr r :=
  (@current_measurable_restriction R h2 n j.+1 Full hFull T hT.1.1.1 (U r)
    (@current_slice_strict_superlevel_measurable R h2 n Full hFull u hc j.+1
      T hT.1.1.1 r)).
Local Notation slice r :=
  (@current_slice_plus R h2 n j Full hFull u hc T hT.1.1.1 hT.1.1.2 r).

(** Source for [admissible_degree_homotopy_formula]: the equation
      g_{#u}T - f_{#u}T = d[H_u(f,g)T] + H_u(f,g)(dT)
    for m > 0, Federer 4.2.2, pp. 397-398.  The hypothesis that dT
    satisfies the admissibility conditions is the statement "If m > 0,
    then dT is also u admissible" of Federer 4.2.2, p. 397. *)
Theorem admissible_degree_homotopy_formula :
  admissible_degree_pushforward hu hg hT -
    admissible_degree_pushforward hu hf hT =
  bdY (admissible_degree_deformation_chain hu hf hg hT) +
    admissible_degree_deformation_chain hu hf hg hB.
Proof.
have hL1 := lebesgue_scalar_is_measure R.
have [hGlim _ _] := @admissible_degree_pushforward_limit R h2 n k u hu g hg
  j.+1 T hT.
have [hFlim _ _] := @admissible_degree_pushforward_limit R h2 n k u hu f hf
  j.+1 T hT.
have [hHlim _ _] := @admissible_degree_deformation_chain_limit R h2 n k u hu
  f g hf hg j.+1 T hT.
have [hHBlim _ _] := @admissible_degree_deformation_chain_limit R h2 n k u hu
  f g hf hg j (bd T) hB.
have [c hcBall] := admissible_chain_ball hf hg hT.
pose c1 := Num.max c 0.
have hc1 : forall x, admissible_domain u x ->
    @current_support R h2 n Full hFull j.+1 T x ->
    NY (f x) <= c1 /\ NY (g x) <= c1.
  move=> x hxW hxT; have [hfc hgc] := hcBall x hxW hxT.
  by rewrite !le_max hfc hgc.
have hc10 : 0 <= c1 + c1 by rewrite addr_ge0 // le_max lexx orbT.
have hxi : 0 < c1 + c1 + 1 by rewrite ltr_wpDl.
have /choice [rs hrs] : forall L : nat, exists r : R,
    [/\ 0 < r, r < L.+1%:R^-1, True, (M j (slice r) < +oo)%E &
      (((r^-1) ^+ j)%:E * M j (slice r) <=
        (L.+1%:R^-1 / (c1 + c1 + 1))%:E)%E].
  move=> L; have hL : 0 < L.+1%:R^-1 :> R by rewrite invr_gt0 ltr0n.
  have hL' : 0 < L.+1%:R^-1 / (c1 + c1 + 1) by rewrite divr_gt0.
  exact: (admissible_slice_good_radius hu hT
    (measure_almost_everywhere_true hL1) hL' hL).
have hrs' L : 0 < rs L /\ rs L < L.+1%:R^-1.
  by case: (hrs L).
have hSlice L :
    (MY (1 + j)%N (chain (slice (rs L))) <= (L.+1%:R^-1)%:E)%E.
  have [hr0 _ _ hFin hSmall] := hrs L.
  apply: le_trans (@admissible_slice_chain_mass R h2 n k u hu f g hf hg j T
    hT c1 (rs L) hc1 hr0 hFin) _.
  rewrite EFinM -muleA.
  apply: le_trans (lee_wpmul2l _ hSmall) _; first by rewrite lee_fin.
  rewrite -EFinM lee_fin mulrCA ger_pMr ?invr_gt0 ?ltr0n //.
  by rewrite ler_pdivrMr // mul1r lerDl.
have hW1 := current_mass_convergence_is_weak
  (admissible_homotopy_radii_sequence hrs' hHlim).
have hW2 := current_weak_limit_boundary hW1.
have hEq : bdY (admissible_degree_deformation_chain hu hf hg hT) =
    admissible_degree_pushforward hu hg hT -
    admissible_degree_pushforward hu hf hT -
    admissible_degree_deformation_chain hu hf hg hB.
  apply: (current_weak_sequence_limit_unique hW2).
  apply: current_mass_convergence_is_weak=> e he.
  have he4 : 0 < e / 4 by rewrite divr_gt0 ?ltr0n.
  have [i1 hi1] := admissible_homotopy_radii_sequence hrs' hGlim he4.
  have [i2 hi2] := admissible_homotopy_radii_sequence hrs' hFlim he4.
  have [i3 hi3] := admissible_homotopy_radii_sequence hrs' hHBlim he4.
  have [i4 hi4] := real_reciprocal_below he4.
  exists (maxn (maxn i1 i2) (maxn i3 i4))=> L.
  rewrite !geq_max=> /andP [/andP [hL1' hL2] /andP [hL3 hL4]].
  have [hr0 _ _ _ _] := hrs L.
  rewrite (admissible_superlevel_chain_homotopy hu hf hg hT hB hr0).
  rewrite admissible_homotopy_shift.
  have -> : e = e / 4 + e / 4 + e / 4 + e / 4 by lra.
  rewrite !EFinD.
  apply: le_lt_trans (admissible_homotopy_mass_split _ _) _.
  apply: lteD; last first.
    apply: le_lt_trans (hSlice L) _; rewrite lte_fin.
    apply: le_lt_trans hi4.
    by rewrite lef_pV2 ?posrE ?ltr0n // ler_nat ltnS.
  apply: le_lt_trans (admissible_homotopy_mass_split _ _) _.
  apply: lteD; last exact: hi3.
  apply: le_lt_trans (admissible_homotopy_mass_split _ _) _.
  by apply: lteD; [exact: hi1|exact: hi2].
by rewrite hEq subrK.
Qed.
End Positive.

Section Zero.
Local Notation bdY := (@current_boundary R h2 k 0%N FullY hFullY).
Variable T : C 0%N.
Hypothesis hT : is_admissible_degree_current u T.

(** Source for [admissible_degree_homotopy_formula_zero]: the equation
      g_{#u}T - f_{#u}T = d[H_u(f,g)T]
    for m = 0, Federer 4.2.2, p. 398 ("In case m = 0 the corresponding
    argument is trivial"). *)
Theorem admissible_degree_homotopy_formula_zero :
  admissible_degree_pushforward hu hg hT -
    admissible_degree_pushforward hu hf hT =
  bdY (admissible_degree_deformation_chain hu hf hg hT).
Proof.
have [hGlim _ _] := @admissible_degree_pushforward_limit R h2 n k u hu g hg
  0%N T hT.
have [hFlim _ _] := @admissible_degree_pushforward_limit R h2 n k u hu f hf
  0%N T hT.
have [hHlim _ _] := @admissible_degree_deformation_chain_limit R h2 n k u hu
  f g hf hg 0%N T hT.
pose rs := fun L : nat => L.+1%:R^-1 / 2 : R.
have hrs L : 0 < rs L /\ rs L < L.+1%:R^-1.
  have hL : 0 < L.+1%:R^-1 :> R by rewrite invr_gt0 ltr0n.
  split; first by rewrite divr_gt0 ?ltr0n.
  by rewrite ltr_pdivrMr ?ltr0n // ltr_pMr // ltr1n.
have hW1 := current_mass_convergence_is_weak
  (admissible_homotopy_radii_sequence hrs hHlim).
have hW2 := current_weak_limit_boundary hW1.
apply/esym/(current_weak_sequence_limit_unique hW2).
apply: current_mass_convergence_is_weak=> e he.
have he2 : 0 < e / 2 by rewrite divr_gt0 ?ltr0n.
have [i1 hi1] := admissible_homotopy_radii_sequence hrs hGlim he2.
have [i2 hi2] := admissible_homotopy_radii_sequence hrs hFlim he2.
exists (maxn i1 i2)=> L; rewrite geq_max=> /andP [hL1 hL2].
have [hr0 _] := hrs L.
rewrite (admissible_superlevel_chain_homotopy_zero hu hf hg hT hr0).
rewrite admissible_homotopy_interchange.
rewrite [e]splitr EFinD.
apply: le_lt_trans (admissible_homotopy_mass_split _ _) _.
by apply: lteD; [exact: hi1|exact: hi2].
Qed.
End Zero.

(** Source for [admissible_homotopy_formula]: the equation
      g_{#u}T - f_{#u}T = d[H_u(f,g)T] + H_u(f,g)(dT)
    for an m dimensional u admissible current T, m > 0, Federer 4.2.2,
    pp. 397-398. *)
Theorem admissible_homotopy_formula j (T : C j.+1)
    (hA : is_admissible_current u T) :
  admissible_pushforward hu hg hA - admissible_pushforward hu hf hA =
  @current_boundary R h2 k j.+1 FullY hFullY
    (admissible_deformation_chain hu hf hg hA) +
  admissible_deformation_chain hu hf hg (admissible_boundary_current hA).
Proof. exact: admissible_degree_homotopy_formula. Qed.

(** Source for [admissible_homotopy_formula_zero]: the equation
      g_{#u}T - f_{#u}T = d[H_u(f,g)T]
    for a 0 dimensional u admissible current T, Federer 4.2.2,
    p. 398. *)
Theorem admissible_homotopy_formula_zero (T : C 0%N)
    (hA : is_admissible_current u T) :
  admissible_pushforward hu hg hA - admissible_pushforward hu hf hA =
  @current_boundary R h2 k 0%N FullY hFullY
    (admissible_deformation_chain hu hf hg hA).
Proof. exact: admissible_degree_homotopy_formula_zero. Qed.
End AdmissibleDeformationHomotopy.
