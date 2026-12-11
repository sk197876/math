(** Giusti (2003), section 10.2, equations (10.23)–(10.24).
    Sum the scalar estimates in orthonormal coordinates for the
    squared gradient and the squared distance to its mean. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import EuclideanInnerProduct InnerMetric InnerNorm EuclideanLebesgueDimensions
  MeasureUP MeasureRestriction MeasureIntegralUP SummableRealFunctionUP EllipticFiniteTestIntegrals.
From Giusti2003 Require Import BoundaryHalfCube BoundaryHalfCubeOscillation.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryFiniteHalfCubeOscillation.
Variables (R : realType) (n : nat) (J : finType).
Local Notation m := (n.+1).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation E := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation Q := (@giusti_10_7_half_cube R n r).
Local Notation mu := (measure_restrict Leb Q).
Local Notation hm := (measure_restrict_is_measure hLeb Q).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation mass := (r*(2*r)^+n).
Variable f : J -> E -> R.

Theorem giusti_10_7_finite_half_cube_square_from_supremum (B b : J -> R) :
  (forall j, 0 <= B j) -> (forall j, I (fun x => (f j x)^+2) (b j)) ->
  (forall j x, Q x -> `|f j x| <= B j) ->
  I (fun x => \sum_j (f j x)^+2) (\sum_j b j) /\
  \sum_j b j <= (2:R)^+n*r^+m*(\sum_j (B j)^+2).
Proof.
move=> hB hb hSup; split.
- exact: (@elliptic_finite_test_integrals_sum R E mu hm J _ _ hb).
rewrite mulr_sumr.
apply: ler_sum=> j _.
exact: (@giusti_10_7_half_cube_square_from_supremum R n r hr (f j) (B j) (b j) (hB j) (hb j) (hSup j)).
Qed.

Theorem giusti_10_7_finite_half_cube_oscillation_from_lipschitz (a b L : J -> R) :
  (forall j, 0 <= L j) -> (forall j, I (f j) (a j)) -> (forall j, I (fun x => (f j x)^+2) (b j)) ->
  (forall j x y, Q x -> Q y -> `|f j x-f j y| <= L j*NX (x-y)) ->
  exists c, I (fun x => \sum_j (f j x-a j/mass)^+2) c /\
    0 <= c <= ((4*(2:R)^+n * m%:R)*r^+m.+2)*(\sum_j (L j)^+2).
Proof.
move=> hL ha hb hLip.
have [d hd] := choice (fun j => @giusti_10_7_half_cube_square_oscillation_from_lipschitz R n r hr
  (f j) (a j) (b j) (L j) (hL j) (ha j) (hb j) (hLip j)).
exists (\sum_j d j); split.
- exact: (@elliptic_finite_test_integrals_sum R E mu hm J _ _ (fun j => (hd j).1)).
apply/andP; split.
- by apply: sumr_ge0=> j _; exact: (andP (hd j).2).1.
rewrite mulr_sumr; apply: ler_sum=> j _.
exact: (andP (hd j).2).2.
Qed.
End BoundaryFiniteHalfCubeOscillation.
