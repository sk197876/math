(** Federer (1969), 4.2.26, pp. 426 and 429. Geometric
    bounds for the integral approximants with shrinking support
    used in the deformation on p. 431. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm NormDifferentialUP HilbertFormCompactness
  SmoothCompactSet EuclideanClosedSupportTube
  CurrentSpaces CurrentMassSealed CurrentSupportGeometry
  RectifiableCurrentApproximationUP IntegralCurrentClassesUP
  IntegralCurrentInclusions
  LipschitzNeighbourhoodRetractUP
  FlatChainsModNuCongruence FlatChainsModNuInterior FlatChainsModNuSize
  FlatChainsModNuMass FlatChainsModNuMassApprox FlatChainsModNuBoundaryApprox
  NuDeformationApproximationSupportStep.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [nu_deformation_approximation_error]: the geometric
    choices of the errors in Federer 4.2.26, pp. 426 and 429,
    normalized so that two such errors sum to at most one over
    all indices. They also give the shrinking radii on p. 431. *)
Definition nu_deformation_approximation_error (R : realType) (i : nat) : R :=
  (2^-1)^+i.+2.

(** Source for [nu_deformation_approximation_error_positive]: each
    geometric cutoff radius is positive, as required in the supporting
    sequence construction for Federer 4.2.26, pp. 429 and 431. *)
Lemma nu_deformation_approximation_error_positive (R : realType) i :
  0 < @nu_deformation_approximation_error R i.
Proof.
by rewrite /nu_deformation_approximation_error exprn_gt0 ?invr_gt0 ?ltr0n.
Qed.

(** Source for [nu_deformation_approximation_error_small]: the
    geometric radii and errors of Federer 4.2.26, pp. 426, 429
    tend to zero uniformly in the tail. *)
Lemma nu_deformation_approximation_error_small (R : realType) (e : R) :
  0 < e -> exists N, forall i, (N <= i)%N ->
    @nu_deformation_approximation_error R i < e.
Proof.
move=> he; have [N hN] := nu_mass_geometric_small he.
exists N => i hi.
have hi' : (N <= i.+2)%N := leq_trans (leq_trans hi (leqnSn i)) (leqnSn i.+1).
exact: hN _ hi'.
Qed.

(** Source for [nu_deformation_approximation_error_sum]: the sum
    of two geometric errors over any prefix is at most one,
    supporting the summability in Federer 4.2.26, p. 429. *)
Lemma nu_deformation_approximation_error_sum (R : realType) N :
  \sum_(i < N) (@nu_deformation_approximation_error R i +
     @nu_deformation_approximation_error R i) <= 1.
Proof.
pose q := @nu_deformation_approximation_error R.
have hStep i : q i.+1 = q i / 2 by
  rewrite /q /nu_deformation_approximation_error exprS mulrC.
have hSum j : \sum_(i < j) q i = 2 * (q 0%N - q j).
  elim: j => [|j ih]; first by rewrite big_ord0 subrr mulr0.
  rewrite big_ord_recr /= ih hStep; lra.
have hStart : q 0%N = 1 / 4.
  by rewrite /q /nu_deformation_approximation_error exprS expr1; field.
have hQ : 0 <= q N := ltW (@nu_deformation_approximation_error_positive R N).
change (is_true (\sum_(i < N) (q i + q i) <= 1)).
rewrite big_split !hSum hStart.
have hSub : 1 / 4 - q N <= 1 / 4 by rewrite lerBlDr lerDl.
have h2 : 0 <= (2 : R) by lra.
have hl := ler_wpM2l h2 hSub.
apply: le_trans (lerD hl hl) _.
have e : 2 * (1 / 4 : R) + 2 * (1 / 4 : R) = 1 by field.
by rewrite e.
Qed.

(** Source for [nu_deformation_approximation_error_decreasing]:
    the geometric bound for the difference of consecutive
    approximants of Federer 4.2.26, p. 426. *)
Local Lemma nu_deformation_approximation_error_decreasing
    (R : realType) i :
  @nu_deformation_approximation_error R i.+1 <=
  @nu_deformation_approximation_error R i.
Proof.
pose q := @nu_deformation_approximation_error R.
have h : 0 < q i := @nu_deformation_approximation_error_positive R i.
have e : q i.+1 = q i / 2 by
  rewrite /q /nu_deformation_approximation_error exprS mulrC.
change (is_true (q i.+1 <= q i)).
rewrite e; lra.
Qed.

Section NuDeformationApproximationSupportSequence.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variables nu m : nat.
Local Notation Int A x := (norm_domain_interior NX A x).
Local Notation tube := (@euclidean_closed_support_tube R n).
Local Notation CT := (@current_space R h2 n U hU m).
Local Notation IF := (@is_integral_flat_current R h2 n U hU m).
Local Notation IFIn E := (@is_integral_flat_current_supported_in R h2 n U hU
  m E).
Local Notation Intg E := (@is_integral_current_supported_in R h2 n U hU m E).
Local Notation Rect E := (@is_rectifiable_current_supported_in R h2 n m U hU E).
Local Notation spt := (@current_support R h2 n U hU m).
Local Notation sptnu := (@nu_support R h2 n U hU nu m).
Local Notation M := (@CurrentMass.value R h2 n m U hU).
Local Notation Mnu := (@nu_mass R h2 n U hU nu m).
Local Notation Fnu E := (@nu_flat_size R h2 n U hU E nu m).
Local Notation q := (@nu_deformation_approximation_error R).
Variable E : smooth_compact_set hNX U.

(** Source for [nu_deformation_shrinking_approximation]:
    the approximating sequence of Federer 4.2.26, p. 426
    with explicit geometric flat and mass bounds, and with
    supports approaching the modular support of p. 425. *)
Definition nu_deformation_shrinking_approximation (T : CT) (Ps : nat -> CT) :
    Prop :=
  @nu_approximating_sequence R h2 n U hU nu E m T Ps /\
  (forall i, spt (Ps i) `<=` tube (sptnu T) (q i)) /\
  (forall i, (Fnu E (Ps i - T) <= (q i)%:E)%E) /\
  (forall i, (M (Ps i) <= Mnu T + (q i)%:E)%E) /\
  (sptnu T = set0 -> forall i, Ps i = 0).

Hypothesis hRet : @is_metric_lipschitz_neighbourhood_retract R XT U
  (smooth_compact_carrier E).
Variable T : CT.
Hypothesis hT : IF T.
Hypothesis hTE : forall x, spt T x -> Int (smooth_compact_carrier E) x.

(** Source for [nu_deformation_support_approximating_sequence]:
    the approximating sequences of Federer 4.2.26, p. 426, can
    be taken with shrinking ordinary supports around the modular
    support, by p. 425. They give the single sequence in degree
    zero and supply the two positive-degree sequences on pp. 429
    and 431. *)
Theorem nu_deformation_support_approximating_sequence :
  exists Ps : nat -> CT, nu_deformation_shrinking_approximation T Ps.
Proof.
have hStep i := @nu_deformation_support_approx_step R h2 n U hU nu m E
  hRet T hT hTE (q i) (q i) (@nu_deformation_approximation_error_positive R i)
  (@nu_deformation_approximation_error_positive R i).
have [Ps hP] := choice hStep.
have hPI i : Intg E (Ps i) := (hP i).1.
have hPS i : spt (Ps i) `<=` tube (sptnu T) (q i) := (hP i).2.1.
have hPF i : (Fnu E (Ps i - T) <= (q i)%:E)%E := (hP i).2.2.1.
have hPM i : (M (Ps i) <= Mnu T + (q i)%:E)%E := (hP i).2.2.2.1.
have hPZ : sptnu T = set0 -> forall i, Ps i = 0.
  by move=> hZ i; exact: (hP i).2.2.2.2.
have hTE' := @federer_4_2_26_interior_integral_flat R h2 n U hU E m T
  hT hTE.
exists Ps; split; last by split=> //; split=> //; split.
split; first exact hPI.
split.
- exists 1 => N.
  have hCon i : (Fnu E (Ps i.+1 - Ps i) <= (q i + q i)%:E)%E.
    have e : Ps i.+1 - Ps i = (Ps i.+1 - T) + (T - Ps i)
      by rewrite addrA subrK.
    rewrite e.
    apply: le_trans (@nu_flat_size_add_any R h2 n U hU nu E m _ _) _.
    rewrite -[T - Ps i]opprB (@nu_flat_size_opp R h2 n U hU E nu m).
    apply: le_trans (leeD (hPF i.+1) (hPF i)) _.
    rewrite EFinD; apply: leeD (lexx _).
    by rewrite lee_fin; exact: nu_deformation_approximation_error_decreasing.
  have hSum : (\sum_(i < N) Fnu E (Ps i.+1 - Ps i) <=
      \sum_(i < N) (q i + q i)%:E)%E.
    by apply: lee_sum => i _; exact: hCon.
  apply: le_trans hSum _.
  by rewrite sumEFin lee_fin; exact: nu_deformation_approximation_error_sum.
- split.
  + move=> e he; have [N hN] := nu_deformation_approximation_error_small he.
    exists N => i hi; apply: le_trans (hPF i) _.
    by rewrite lee_fin; exact: ltW (hN i hi).
  + split.
    * move=> e he; have [N hN] := nu_deformation_approximation_error_small he.
      exists N => i hi; apply: le_trans (hPM i) _.
      apply: leeD (lexx _) _; by rewrite lee_fin; exact: ltW (hN i hi).
    * move=> t ht.
      have [e [he hNear]] := @federer_4_2_26_mass_lower_semicontinuous
        R h2 n U hU nu E m T t hTE' ht.
      have [N hN] := nu_deformation_approximation_error_small he.
      exists N => i hi.
      have hRi : Rect E (Ps i) :=
        integral_current_is_rectifiable_supported (hPI i).
      apply: lt_le_trans (@nu_mass_le_rect_mass R h2 n U hU nu E m _ hRi).
      apply: hNear; first exact: rectifiable_current_is_integral_flat_supported
        hRi.
      apply: le_lt_trans (hPF i) _.
      by rewrite lte_fin; exact: hN i hi.
Qed.
End NuDeformationApproximationSupportSequence.
