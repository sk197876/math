(** Federer (1969), 4.2.26, pp. 423–424 and 431.
    The ordinary error currents cost their masses in the
    compact factor, and the literal multiples vanish. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal.
From Federer Require Import RealNormUP NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentMassSealed
  IntegralCurrentClassesUP RectifiableCurrentApproximationUP
  FlatChainsModNuSize FlatChainsModNuMassApprox ExtendedRealOrderLimit
  NuDeformationLimitAlgebra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationUnitErrors.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable K : smooth_compact_set hNX U.
Variables nu p : nat.
Local Notation C := (@current_space R h2 n U hU p).
Local Notation Fnu := (@nu_flat_size R h2 n U hU K nu p).
Local Notation massBase := (@CurrentMass.value R h2 n p U hU).
Local Notation rectIn :=
  (@is_rectifiable_current_supported_in R h2 n p U hU K).
Local Notation IFIn :=
  (@is_integral_flat_current_supported_in R h2 n U hU p K).

(** Source for [nu_deformation_error_add_multiple]:
    the original mass of the residual term bounds the
    flat size in the decomposition of p. 423, with the
    multiple of nu discarded as on Federer p. 424. *)
Lemma nu_deformation_error_add_multiple (P E Q : C) :
  rectIn E -> IFIn Q -> (Fnu ((P + E + Q *+ nu) - P) <= massBase E)%E.
Proof.
move=> hE hQ.
have -> : P + E + Q *+ nu - P = E + Q *+ nu.
  by rewrite -[P + E + Q *+ nu]addrA
    [P + (E + Q *+ nu)]addrC addrK.
rewrite (@nu_deformation_flat_size_add_multiple R h2 n U hU K nu
  p E Q hQ).
exact: (@nu_flat_size_le_rect_mass R h2 n U hU nu K p E hE).
Qed.

(** Source for [nu_deformation_error_subtract_multiple]:
    the residual bound of Federer 4.2.26, pp. 423–424,
    in the form for the skeleton term on p. 431. *)
Lemma nu_deformation_error_subtract_multiple (P E Q : C) :
  rectIn E -> IFIn Q -> (Fnu (P - (P - E - Q *+ nu)) <= massBase E)%E.
Proof.
move=> hE hQ.
have -> : P - (P - E - Q *+ nu) = E + Q *+ nu.
  by rewrite !opprB !addrA [P + Q *+ nu + E]addrAC
    -[P + E + Q *+ nu]addrA
    [P + (E + Q *+ nu)]addrC addrK.
rewrite (@nu_deformation_flat_size_add_multiple R h2 n U hU K nu
  p E Q hQ).
exact: (@nu_flat_size_le_rect_mass R h2 n U hU nu K p E hE).
Qed.

(** Source for [nu_deformation_error_limit]:
    any error bounded by scalars tending to zero has
    zero limit in the original flat size, Federer
    4.2.26, pp. 424 and 431. *)
Lemma nu_deformation_error_limit (Y Z : nat -> C) (a : nat -> \bar R) :
  (forall i, (Fnu (Y i - Z i) <= a i)%E) ->
  extended_order_limit a 0%E ->
  forall e : R, 0 < e -> exists N, forall i, (N <= i)%N ->
    (Fnu (Y i - Z i) < e%:E)%E.
Proof.
move=> hA [_ hLim] e he.
have heE : (0 < e%:E)%E by rewrite lte_fin.
have [N hN] := hLim e%:E heE.
exists N=> i hi.
exact: le_lt_trans (hA i) (hN i hi).
Qed.
End NuDeformationUnitErrors.
