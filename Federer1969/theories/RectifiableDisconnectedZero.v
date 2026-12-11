(** Federer (1969), 4.1.29, p. 386, compact-subset example:
    positive-dimensional rectifiable currents indexed by a totally
    disconnected compact set vanish. The original mass approximation
    is retained. No finite-mass, support or flatness premise is added
    to the definition; these conclusions follow from its actual witnesses. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient Hom RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct LipschitzUP LipschitzBasic SmoothCompactSet
  CurrentSpaces CurrentMassSealed CurrentMassBasic CurrentMassZeroDetection
  CurrentMassFiniteAlgebra VectorDaniellDualExtension
  PolyhedralCurrentFlat RectifiableCurrentApproximationUP
  RectifiableCurrentWitnesses PolyhedralDisconnectedImageZero
  EuclideanLineEmptyInterior.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section DisconnectedRectifiableCurrents.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variables n j : nat.
Local Notation X := (R_n R n).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation MX := (real_norm_metric_space hNX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Variable K : smooth_compact_set hNX U.
Hypothesis hDisconnected : @totally_disconnected MX (smooth_compact_carrier K).
Local Notation C := (@current_space R h2 n U hU j.+1).
Local Notation Approx := (@is_rectifiable_image_approximant R h2 n j.+1 U hU K).
Local Notation Rect := (@is_rectifiable_current_supported_in R h2 n j.+1 U hU K).
Local Notation M := (@CurrentMass.value R h2 n j.+1 U hU).

(** Source for [rectifiable_disconnected_approximant_zero]:
    every defining fixed-K approximation has zero image in the
    compact-subset example of 4.1.29, p. 386. Its source
    dimension, compact source and Lipschitz map remain arbitrary,
    exactly as in 4.1.24, p. 380. *)
Lemma rectifiable_disconnected_approximant_zero (Q : C) : Approx Q -> Q = 0.
Proof.
move=> [d [Z [hZ [J [f [hImage [hLip [P [hP [hJK hValue]]]]]]]]]].
rewrite -hValue /polyhedral_lipschitz_image.
exact: (@polyhedral_disconnected_lipschitz_image_zero R h2 d n j
  Z U hZ hU J (smooth_compact_carrier K) hDisconnected f hImage
  (metric_lipschitz_is_local hLip) hJK P hP
  (ex_intro _ J (@integral_polyhedral_current_flat_supported
    R h2 d j.+1 Z hZ J P hP))).
Qed.

(** Source for [rectifiable_disconnected_current_zero]: mass
    limits of the zero approximants are zero, completing the
    fixed-K assertion in 4.1.29, p. 386. Finite mass
    is derived at tolerance one. The previously proved scalar
    small-value and mass-separation laws finish the argument. *)
Theorem rectifiable_disconnected_current_zero (T : C) : Rect T -> T = 0.
Proof.
move=> hRect.
have hSmall (epsilon : R) (hEpsilon : 0 < epsilon) :
    (M T < epsilon%:E)%E.
  have [Q [hQ hError]] := @hRect epsilon hEpsilon.
  have hZero := @rectifiable_disconnected_approximant_zero Q hQ.
  by rewrite hZero subr0 in hError.
have hFinite : (M T < +oo)%E.
  exact: (lt_trans (@hSmall 1 ltr01) (ltry 1)).
have [b [hB hValue]] := @current_finite_mass_value R h2 n j.+1 U hU T hFinite.
have hAbsolute (epsilon : R) (hEpsilon : 0 < epsilon) : `|b| < epsilon.
  have hBound := @hSmall epsilon hEpsilon.
  rewrite hValue lte_fin in hBound.
  by rewrite ger0_norm.
have hZero : b = 0 := @real_small_zero R b hAbsolute.
apply: (@current_mass_zero_implies_zero R h2 n j.+1 U hU T).
by rewrite hValue hZero.
Qed.

(** Source for [rectifiable_disconnected_current_iff_zero]: the
    original same-index class is precisely the zero group in
    the example of 4.1.29, p. 386. The reverse inclusion
    uses the original zero-current witness, also for empty K. *)
Theorem rectifiable_disconnected_current_iff_zero (T : C) : Rect T <-> T = 0.
Proof.
split; first exact: rectifiable_disconnected_current_zero.
move=> ->; exact: (@rectifiable_current_zero R h2 n j.+1 U hU K).
Qed.
End DisconnectedRectifiableCurrents.

(** Source for [rectifiable_line_empty_interior_zero]: the
    displayed equality R_(1,K)(R)={0} in 4.1.29, p. 386.
    Empty interior gives the needed disconnectedness on the actual
    Euclidean line. The result also holds on any original open U
    containing K. No positive-measure witness is constructed here. *)
Theorem rectifiable_line_empty_interior_zero (R : realType)
    (h2 : (1+1 : R) != 0) (U : set (R_n R 1%N))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R 1%N)) U x)
    (K : smooth_compact_set
      (inner_norm_real_norm (@euclidean_inner_productP R 1%N)) U) :
  @interior (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R 1%N)))
    (smooth_compact_carrier K) = set0 ->
  forall T : @current_space R h2 1%N U hU 1%N,
    @is_rectifiable_current_supported_in R h2 1%N 1%N U hU K T <-> T = 0.
Proof.
move=> hEmpty T.
exact: (@rectifiable_disconnected_current_iff_zero R h2 1%N 0%N U hU K
  (@euclidean_line_empty_interior_totally_disconnected R
    (smooth_compact_carrier K) hEmpty) T).
Qed.
