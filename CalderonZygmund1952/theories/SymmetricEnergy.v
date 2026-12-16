(** Calderón–Zygmund (1952), Chapter I. The square integral
    of a symmetric differential is the square integral of its trace. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From Federer Require Import MeasureUP MeasureBasic GeometricPowerBounds.

From Federer Require Import RealMetricBackground MeasureIntegralUP
  SummableRealFunctionUP SummableRealArithmetic FiniteSignedRealIntegral
  CharacteristicFunctionUP CharacteristicFunctionSealed
  MeasureCharacteristicIntegral.

From Federer Require Import EuclideanBallVolume EuclideanClosedBallVolume
  EuclideanLebesgueDimensions BorelRegularMeasureUP TopologicalBorel
  EuclideanClosedBallCompact.
From Federer Require Import TensorUP Hom FiniteCoordinates RealNormUP NormMetric
  HilbertFormCompactness NormDifferentialUP NormClassOneUP NormRegularity
  NormDifferentialDirectional NormPartialDerivative NormRegularityBilinear
  NormDifferentialScalarProduct NormRegularityOperations NormDifferentialSubtraction
  FiniteNormEquivalence SmoothCompactSet NormCompactScalarSummability
  EuclideanDistributionMeasureContext CompactScalarKernelDirectional
  CompactScalarDirectionalIntegralZero EllipticMixedDirectionals.
From CalderonZygmund1952 Require Import CellIntegrals CompactPartial PartialProducts.
From Federer Require Import StieltjesDistributionFunction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SymmetricEnergy.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation B := (@metric_closed_ball R X).
Local Notation V := (R_n R m).
Local Notation vol := (@euclidean_lebesgue_measure R m).
Local Notation mv := (euclidean_lebesgue_is_measure R m).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation chi := (@CharacteristicFunction.value R X).
Local Notation int f b := (is_measure_integral vol (real_total_integrand f) b%:E).
Local Notation hN := (inner_norm_real_norm hB).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation hR := (@scalar_absolute_value_norm R).
Local Notation e := (@coordinate_basis R m).
Local Notation smooth := (norm_class_all_orders hN hR (fun _ => True)).
Local Notation diff := (@has_norm_differential R V R^o N abs (fun _ => True)).
Local Notation field := (@is_norm_class_one_field R V R^o N abs (fun _ => True)).
Local Notation der := (@has_norm_partial_derivative R m R^o abs).
Variables (s : R) (F : 'I_m -> V -> R) (A : 'I_m -> 'I_m -> V -> R).
Hypotheses (sf : forall j, smooth (F j)) (ofr : forall j, cz_supported s (F j))
  (sa : forall i j, smooth (A i j)) (oa : forall i j, cz_supported s (A i j))
  (grad : forall i j, cz_partial i (F j) (A i j))
  (sym : forall i j, A i j = A j i).

(** Source for [cz_mixed_integral]: blueprint eq:weak:L2.
    Integrate first in the i direction and then in the j
    direction. Commutation cancels the second derivative. *)
Lemma cz_mixed_integral (i j : 'I_m) :
  int (fun x => (A i j x)^+2-A i i x*A j j x) 0.
Proof.
have [u [_ _ du]] := cz_partial_exists i (sa j i) (oa j i).
have [v [_ _ dv]] := cz_partial_exists j (sa i i) (oa i i).
have eq := cz_partial_commute (sf i) (sa j i) (sa i i) (grad j i) (grad i i) du dv.
have left := cz_partial_parts (sf j) (sa j i) (ofr j) (grad i j) du.
have right := cz_partial_parts (sf j) (sa i i) (ofr j) (grad j j) dv.
have both := real_total_integral_subtract mv left right.
rewrite subrr eq (sym j i) in both.
have e : (fun x => A i j x*A i j x + F j x*v x - (A j j x*A i i x + F j x*v x)) =
    (fun x => (A i j x)^+2-A i i x*A j j x).
  by apply: funext=> x; ring.
by rewrite e in both.
Qed.

(** Source for [cz_symmetric_energy]: blueprint eq:weak:L2.
    Sum the mixed integral identities before separating the
    two nonnegative integrals. *)
Theorem cz_symmetric_energy (b : R) :
  int (fun x => (\sum_i A i i x)^+2) b ->
  int (fun x => \sum_i \sum_j (A i j x)^+2) b.
Proof.
move=> trace.
pose H i j x := (A i j x)^+2-A i i x*A j j x.
have row i : int (fun x => \sum_j H i j x) 0.
  have hi := @cz_sum_integral R X vol mv [the finType of 'I_m]
    (H i) (fun _ => 0) (cz_mixed_integral i).
  by rewrite big1 // in hi.
have all := @cz_sum_integral R X vol mv [the finType of 'I_m]
  (fun i x => \sum_j H i j x) (fun _ => 0) row.
have zero : (\sum_(i < m) (0:R)) = 0 by rewrite big1.
rewrite zero in all.
have both := real_total_integral_add mv all trace.
have eq : (fun x => (\sum_i \sum_j H i j x) + (\sum_i A i i x)^+2) =
    (fun x => \sum_i \sum_j (A i j x)^+2).
  apply: funext=> x; rewrite expr2 big_distrl /= -big_split /=.
  apply: eq_bigr=> i _; rewrite big_distrr /= -big_split /=.
  apply: eq_bigr=> j _; rewrite /H; ring.
by rewrite eq add0r in both.
Qed.

(** Source for [cz_component_energy]: blueprint eq:weak:L2.
    Each entry of the symmetric differential contributes a
    nonnegative term to the energy. *)
Theorem cz_component_energy (b : R) (i j : 'I_m) :
  int (fun x => (\sum_i A i i x)^+2) b ->
  exists a, int (fun x => (A i j x)^+2) a /\ a <= b.
Proof.
move=> trace.
have cls := @norm_class_scalar_product R V R^o N abs hN hR (fun _ => True)
  (A i j) (A i j) 0%N (sa i j 0%N) (sa i j 0%N).
have eq : (fun x => (A i j x)^+2) = (fun x => A i j x * A i j x).
  by apply: funext=> x; rewrite expr2.
have off : cz_supported s (fun x => A i j x * A i j x).
  by move=> x far; rewrite (@oa i j x far) mul0r.
have [a ai] := cz_compact_integral (norm_class_continuous cls) off.
rewrite eq; exists a; split=> //.
apply: (real_total_integral_le mv ai (cz_symmetric_energy trace))=> x.
change (is_true (A i j x * A i j x <= \sum_k \sum_l (A k l x)^+2)).
rewrite -expr2 (bigD1 i) //=.
apply: (le_trans (y := \sum_k (A i k x)^+2)).
- rewrite (bigD1 j) //= lerDl.
  by apply: sumr_ge0=> k _; exact: sqr_ge0.
rewrite lerDl; by apply: sumr_ge0=> k _; apply: sumr_ge0=> l _; exact: sqr_ge0.
Qed.
End SymmetricEnergy.
