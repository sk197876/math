(** Federer (1969), 4.2.2, pp. 397-398: the equation
      f_{#u}(dT) = d(f_{#u}T)
    for an m dimensional u admissible current T, m > 0.  For r > 0,
    d(T restricted to U_r) = (dT) restricted to U_r - <T,u,r+> by the
    definition of the slice in 4.2.1, hence
      d f#(T restricted to U_r) = f#[(dT) restricted to U_r] - f#<T,u,r+>.
    Along radii r_L -> 0+ with r_L^(1-m) M<T,u,r_L+> -> 0 the masses
    M f#<T,u,r_L+> <= r_L^(1-m) M<T,u,r_L+> tend to 0; the mass limits
    f#(T restricted to U_r) -> f_{#u}T and
    f#[(dT) restricted to U_r] -> f_{#u}(dT) are weak limits, and the
    boundary commutes with weak limits.  The degree is written
    m = j + 1. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct NormOpenDomainLaws SmoothCompactSet
  ArchimedeanReciprocal CurrentDomain CurrentSpaces CurrentBoundary
  CurrentIntegrationCriterion NormalisedCurrentSealed CurrentMassSealed
  CurrentMassBasic NormalCurrentsUP FlatCurrentsUP FlatCurrentBoundary
  IntegralCurrentInclusions CurrentMeasurableRestriction CurrentSlicesUP
  CurrentWeakSequenceLimit CurrentWeakLimitOperations
  CurrentMassWeakConvergence MeasureAlmostUP MeasureAlmostBasic
  LebesgueScalarMeasure AdmissibleDeformationUP AdmissibleDeformationImage
  AdmissibleDeformationLimit AdmissibleDeformationSuperlevel
  AdmissibleDeformationPushforwardValue AdmissibleDeformationSlice
  AdmissibleDeformationSliceRadii.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section AdmissibleDeformationBoundary.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k j : nat.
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
Local Notation bd := (@current_boundary R h2 n j Full hFull).
Local Notation bdY := (@current_boundary R h2 k j FullY hFullY).
Variable u : X -> R.
Hypothesis hu : is_admissible_weight u.
Local Notation hc := (@admissible_weight_continuous R n u hu).
Variable f : X -> Y.
Hypothesis hf : is_admissible_function u f.
Local Notation image := (@admissible_image R h2 n k u hu f hf).
Variable T : C j.+1.
Hypothesis hT : is_admissible_degree_current u T.
Hypothesis hB : is_admissible_degree_current u (bd T).
Local Notation U r := (@current_slice_strict_superlevel R n Full u r).
Local Notation Tr r :=
  (@current_measurable_restriction R h2 n j.+1 Full hFull T hT.1.1.1 (U r)
    (@current_slice_strict_superlevel_measurable R h2 n Full hFull u hc j.+1
      T hT.1.1.1 r)).
Local Notation Br r :=
  (@current_measurable_restriction R h2 n j Full hFull (bd T) hB.1.1.1 (U r)
    (@current_slice_strict_superlevel_measurable R h2 n Full hFull u hc j
      (bd T) hB.1.1.1 r)).
Local Notation slice r :=
  (@current_slice_plus R h2 n j Full hFull u hc T hT.1.1.1 hT.1.1.2 r).

(** Source for [admissible_superlevel_image_boundary]: for r > 0,
      d f#(T restricted to U_r) = f#[(dT) restricted to U_r] - f#<T,u,r+>,
    from d(T restricted to U_r) = (dT) restricted to U_r - <T,u,r+>
    (4.2.1, p. 395) and d f# = f# d (4.1.14); Federer 4.2.2, p. 398. *)
Lemma admissible_superlevel_image_boundary r : 0 < r ->
  bdY (image (Tr r)) = image (Br r) - image (slice r).
Proof.
move=> hr.
have [hTflat _] := admissible_restriction_flat_mass (hN:=hT.1)
  (@current_slice_strict_superlevel_measurable R h2 n Full hFull u hc j.+1
    T hT.1.1.1 r).
have hDflat : @is_flat_current R h2 n j Full hFull (bd (Tr r)).
  by case: hTflat=> K hK; exists K; exact: flat_current_boundary_supported.
have hS := @admissible_superlevel_domain R h2 n j.+1 u hu T hT.1 r hr.
rewrite (@admissible_image_boundary R h2 n k u hu f hf j (Tr r) hTflat
  hDflat hS).
have hEq : bd (Tr r) = Br r - slice r.
  have hw : hB.1.1.1 = hT.1.1.2 := Prop_irrelevance _ _.
  rewrite /current_slice_plus hw.
  by rewrite opprB addrC subrK.
have [hBflat _] := admissible_restriction_flat_mass (hN:=hB.1)
  (@current_slice_strict_superlevel_measurable R h2 n Full hFull u hc j
    (bd T) hB.1.1.1 r).
have hSB := @admissible_superlevel_domain R h2 n j u hu (bd T) hB.1 r hr.
have hSS := @admissible_slice_domain R h2 n j u hu T hT.1 r hr.
rewrite hEq admissible_image_sub //.
- exact: admissible_restriction_flat hBflat hSB.
- exact: admissible_restriction_flat (admissible_slice_flat hu hT.1 r) hSS.
Qed.

(** Source for [admissible_radii_mass_sequence]: if r_L -> 0+ then a
    mass limit lim_{r -> 0+} G(r) is the mass limit of the sequence
    G(r_L), Federer 4.2.2, p. 397. *)
Let admissible_radii_mass_sequence p (rs : nat -> R)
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

(** Source for [admissible_degree_pushforward_boundary]: the equation
    f_{#u}(dT) = d(f_{#u}T) for m > 0, Federer 4.2.2, pp. 397-398.  The
    hypothesis that dT is u admissible is the statement "If m > 0, then
    dT is also u admissible" of Federer 4.2.2, p. 397. *)
Theorem admissible_degree_pushforward_boundary :
  bdY (admissible_degree_pushforward hu hf hT) =
    admissible_degree_pushforward hu hf hB.
Proof.
have hL1 := lebesgue_scalar_is_measure R.
have [hSlim _ _] := @admissible_degree_pushforward_limit R h2 n k u hu f hf
  j.+1 T hT.
have [hBlim _ _] := @admissible_degree_pushforward_limit R h2 n k u hu f hf
  j (bd T) hB.
have /choice [rs hrs] : forall L : nat, exists r : R,
    [/\ 0 < r, r < L.+1%:R^-1, True, (M j (slice r) < +oo)%E &
      (((r^-1) ^+ j)%:E * M j (slice r) <= (L.+1%:R^-1)%:E)%E].
  move=> L; have hL : 0 < L.+1%:R^-1 :> R by rewrite invr_gt0 ltr0n.
  exact: (admissible_slice_good_radius hu hT
    (measure_almost_everywhere_true hL1) hL hL).
have hrs' L : 0 < rs L /\ rs L < L.+1%:R^-1.
  by case: (hrs L).
have hW1 := current_mass_convergence_is_weak
  (admissible_radii_mass_sequence hrs' hSlim).
have hW2 := current_weak_limit_boundary hW1.
apply: (current_weak_sequence_limit_unique hW2).
apply: current_mass_convergence_is_weak=> e he.
have he2 : 0 < e / 2 by rewrite divr_gt0 ?ltr0n.
have [i1 hi1] := admissible_radii_mass_sequence hrs' hBlim he2.
have [i2 hi2] := real_reciprocal_below he2.
exists (i1 + i2)%N=> L hL.
have [hr0 _ _ hFin hSmall] := hrs L.
rewrite (admissible_superlevel_image_boundary hr0) opprB addrA addrAC.
apply: le_lt_trans (admissible_mass_triangle _ _) _.
rewrite [e]splitr EFinD; apply: lteD.
  by apply: hi1; apply: leq_trans hL; exact: leq_addr.
apply: le_lt_trans (admissible_slice_image_mass hf (hN:=hT.1) hr0 hFin) _.
apply: le_lt_trans hSmall _.
rewrite lte_fin; apply: le_lt_trans hi2.
rewrite lef_pV2 ?posrE ?ltr0n // ler_nat ltnS.
by apply: leq_trans hL; exact: leq_addl.
Qed.

(** Source for [admissible_pushforward_boundary]: f_{#u}(dT) = d(f_{#u}T)
    for an m dimensional u admissible current T, m > 0, Federer 4.2.2,
    pp. 397-398. *)
Theorem admissible_pushforward_boundary (hA : is_admissible_current u T) :
  bdY (admissible_pushforward hu hf hA) =
    admissible_degree_pushforward hu hf hA.2.
Proof.
rewrite /admissible_pushforward.
rewrite (Prop_irrelevance (admissible_current_degree hA) hT).
rewrite (Prop_irrelevance hA.2 hB).
exact: admissible_degree_pushforward_boundary.
Qed.
End AdmissibleDeformationBoundary.
