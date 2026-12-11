(** Federer (1969), 4.2.26, p. 431, (4.2.9)^nu. The finite integral
    grid on a common compact has finitely many modulo-nu classes.
    A limit has the class of an actual term, preserving the original
    compact carrier and both skeleton conditions. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct SmoothCompactSet CurrentSpaces CurrentSupportGeometry
  IntegralCurrentClassesUP IntegralCurrentUnionInclusions
  FlatChainsModNuSize FlatChainsModNuMass FlatChainsModNuInterior
  FlatChainsModNuSplitLimit CubicalSkeleton CubicalRetractionGeometry
  CubicalSkeletonCurrentCover
  NuRepresentativeSignedBalance NuDeformationCubicalFiniteGrid
  NuDeformationCubicalFiniteCodes.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CubicalFiniteLimit.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m nu : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation spt := (@current_support R h2 n Full hFull m).
Local Notation intg := (@is_integral_current R h2 n Full hFull m).
Local Notation basis := (@nu_deformation_cubical_basis R h2 n m).
Local Notation boundary_on_grid :=
  (@nu_deformation_cubical_boundary_support R h2 n m).
Local Notation Fnu J := (@nu_flat_size R h2 n Full hFull J nu m).
Variable K J : smooth_compact_set hNX Full.
Hypothesis hKJ : forall x, smooth_compact_carrier K x ->
  norm_domain_interior NX (smooth_compact_carrier J) x.
Variable P : nat -> C.
Hypothesis hNu : (0 < nu)%N.
Hypothesis hP : forall i, intg (P i).
Hypothesis hK : forall i, spt (P i) `<=` smooth_compact_carrier K.
Hypothesis hS : forall i, spt (P i) `<=` cubical_skeleton n m.
Hypothesis hB : forall i, boundary_on_grid (P i).

(** Source for [nu_deformation_cubical_finite_codes]: the finitely
    many grid cells meeting the common compact, Federer 4.2.5,
    p. 402, and balanced representatives of their integer coefficients,
    Federer 4.2.26, pp. 430–431. Equal codes give equal classes in
    the very same index J because the literal quotient is supported in K. *)
Lemma nu_deformation_cubical_finite_codes :
  exists I : finType, exists f : nat -> I,
    forall i j, f i = f j -> Fnu J (P i - P j) = 0%E.
Proof.
have [q [z [hInj [hZ hCover]]]] := @cubical_closed_cells_enumeration
  R n m (smooth_compact_carrier K) (smooth_compact_is_compact K).
have hSum i : exists c : 'I_q -> int, P i = \sum_a (c a)%:~R *: basis (z a).
  have hGrid := @nu_deformation_cubical_fixed_grid_span R h2 n K q z hInj m
    (P i) hZ hCover (@hP i) (@hK i) (@hS i) (@hB i).
  exact hGrid.
have [c hc] := choice hSum.
pose coeff := @nu_deformation_cubical_coefficient_code nu hNu.
pose I := [the finType of {ffun 'I_q -> (bool * 'I_nu)%type}].
pose f (i : nat) : I := [ffun a => coeff (c i a)].
exists I, f => i j ef.
have hEq a : coeff (c i a) = coeff (c j a).
  have he := congr1 (fun g : I => g a) ef.
  by rewrite /f !ffunE in he.
pose qcoef a := (nu_signed_quotient nu (c i a) -
  nu_signed_quotient nu (c j a))%R.
pose Q := \sum_a (qcoef a)%:~R *: basis (z a).
have hQ := @nu_deformation_cubical_grid_sum_integral R h2 n m q z qcoef.
have eQ : (P i - P j)%R = Q *+ nu.
  rewrite (hc i) (hc j) /Q -sumrB -scaler_nat scaler_sumr.
  apply: eq_bigr => a _.
  rewrite /= -scalerBl scalerA.
  by rewrite (@nu_deformation_cubical_code_difference R nu hNu
    (c i a) (c j a) (hEq a)).
have hDiff : spt (P i - P j) `<=` smooth_compact_carrier K.
  have -> : (P i - P j)%R = (-1 : R) *: (P j) + P i.
    by rewrite scaleN1r addrC.
  exact: current_support_linear_subset (@hK j) (@hK i).
have hNu0 : (nu%:R : R) != 0 by rewrite gt_eqF ?ltr0n.
have eScale : Q = (nu%:R : R)^-1 *: (P i - P j) + 0.
  by rewrite addr0 eQ -scaler_nat scalerA mulVf ?scale1r.
have hQS : spt Q `<=` smooth_compact_carrier K.
  rewrite eScale.
  exact: current_support_linear_subset hDiff
    (@current_support_zero_subset R h2 n m Full hFull K).
have hQI := rectifiable_current_is_integral_flat
  (integral_current_is_rectifiable hQ).
have hQJ := @federer_4_2_26_interior_integral_flat R h2 n Full hFull
  J m Q hQI (fun x hx => @hKJ x (@hQS x hx)).
rewrite eQ.
exact: (@nu_flat_size_multiple R h2 n Full hFull J nu m Q hQJ).
Qed.

(** Source for [nu_deformation_cubical_finite_limit_stabilizes]:
    the tail has the limit's class in the fixed compact quotient
    of Federer 4.2.26, p. 424. The finite code calculation gives
    this for the actual cubical terms on p. 431. *)
Lemma nu_deformation_cubical_finite_limit_stabilizes (W : C) :
  (forall e : R, 0 < e -> exists N : nat, forall i, (N <= i)%N ->
    (Fnu J (P i - W) <= e%:E)%E) ->
  exists N : nat, forall i, (N <= i)%N -> Fnu J (W - P i) = 0%E.
Proof.
move=> hLimit.
have [I [f hEq]] := nu_deformation_cubical_finite_codes.
have [N0 h0] := nu_deformation_finite_code_tail_recurrent f.
exists N0=> i0 hi0.
apply: nu_ereal_small_zero; first exact: nu_flat_size_nonnegative.
move=> e he.
have [N hN] := hLimit e he.
have [i [hi ei]] := h0 i0 hi0 N.
have hZero := hEq i i0 ei.
have eDiff : (W - P i0)%R = (W - P i) + (P i - P i0).
  by rewrite addrA subrK.
rewrite eDiff.
apply: le_trans (@nu_flat_size_add_any R h2 n Full hFull nu J m _ _) _.
rewrite hZero adde0 -opprB nu_flat_size_opp.
exact: hN i hi.
Qed.

(** Source for [nu_deformation_cubical_finite_limit]: select the
    original cubical term representing the limit, retaining its
    compact carrier for the deformation variant of Federer 4.2.26,
    p. 431, including degree zero. *)
Theorem nu_deformation_cubical_finite_limit (W : C) :
  (forall e : R, 0 < e -> exists N : nat, forall i, (N <= i)%N ->
    (Fnu J (P i - W) <= e%:E)%E) ->
  exists i : nat, Fnu J (W - P i) = 0%E.
Proof.
move=> hW.
have [N hN] := nu_deformation_cubical_finite_limit_stabilizes hW.
exists N; exact: hN N (leqnn N).
Qed.
End CubicalFiniteLimit.
