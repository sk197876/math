(** OpenAI (2026), Lemma 2.5. Pass from the first
    variation inequality to the equation of Lemma 2.4. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls HilbertFormCompactness
  TensorUP Hom FiniteCoordinates RealNormUP NormMetric NormDifferentialUP
  NormDifferentialLinear NormDifferentialArithmetic NormClassOneUP NormRegularity
  NormDifferentialDirectional NormPartialDerivative NormRegularityOperations.
From CalderonZygmund1952 Require Import CompactPartial PartialProducts.
From Federer Require Import CompactFunctionSpaceUP CompactFunctionSpace CompactFunctionSpaceLaws
  CompactSupportFunctionUP EuclideanClosedBallCompact RealMetricBackground
  NormClassZeroTopology ScalarSignBorel EuclideanDistributionMeasureContext.
From OpenAI2026aer Require Import TestPartials TestTuple PotentialMeasure PotentialSigned
  PotentialProfile PotentialGradient TestMeasures TestAction GradientGraph GradientRow.
From Federer Require Import PartialLinearMap.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GradientData.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation V := (R_n R m).
Local Notation hN := (inner_norm_real_norm hB).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation hR := (@scalar_absolute_value_norm R).
Local Notation e := (@coordinate_basis R m).
Local Notation smooth := (norm_class_all_orders hN hR (fun _ => True)).
Local Notation diff := (@has_norm_differential R V R^o N abs (fun _ => True)).
Local Notation cont f := (@norm_class_zero R V R^o N abs (fun _ => True) f).

Local Notation K := (@compactly_supported_continuous_functions R X).
Local Notation C := (compact_function_space R X).
Local Notation ev := (@compact_function_evaluate R X).
Local Notation ce := (@compact_function_space_specification R X).
Local Notation T := (GRing.Lmodule.clone R ('I_m.+1 -> C) _).
Local Notation fun0 u := (ev (u ord0)).
Local Notation der u i := (ev (u (lift ord0 i))).
Local Notation signed := (aer_signed_measure R m).
Local Notation act := (@aer_act R m).
Local Notation sizev := (@aer_signed_mass R m).
Variable v : signed.


(** Source for [aer_gradient_factor]: blueprint lt:scalar.
    There are m components and m + 1 measures in each.
    The factor two allows for the two variations. *)
Definition aer_gradient_factor : R := m%:R * (m%:R*2+2).

(** Source for [aer_gradient_factor_nonnegative]: blueprint lt:scalar. *)
Lemma aer_gradient_factor_nonnegative : 0 <= aer_gradient_factor.
Proof.
apply: (mulr_ge0 (ler0n R m)).
exact (addr_ge0 (mulr_ge0 (ler0n R m) (ler0n R 2)) (ler0n R 2)).
Qed.

(** Source for [aer_gradient_data]: blueprint eq:lt:gradient-equation.
    Exchanging the measures of the first coefficient changes
    its sign. This gives the prescribed sign after integration
    by parts. *)
Theorem aer_gradient_data (E : R) :
  0 <= E -> aer_gradient_inequality v E ->
  exists (F : 'I_m -> 'I_m -> signed) (g : 'I_m -> signed),
    aer_gradient_equation v F g /\ aer_gradient_cost F g <= aer_gradient_factor*E.
Proof.
move=> en bd.
have [P rows] := choice (fun j => aer_gradient_row j bd en).
pose F (i j : 'I_m) := P j (lift ord0 i).
pose g (j : 'I_m) := ((P j ord0).2, (P j ord0).1).
exists F,g; split.
- move=> j f u s sf s4 off du.
  rewrite ((rows j).2 f u s sf s4 off du).
  have opp : act (g j) f = - act (P j ord0) f by rewrite /g /aer_act /= opprB.
  by rewrite opp opprK addrC.
have bs j : sizev (g j) <= 2*E.
  by rewrite /g /aer_signed_mass /= addrC; exact ((rows j).1 ord0).
apply: (le_trans (y := \sum_(j < m) ((\sum_(i < m) (2*E)) + 2*E))).
- apply: ler_sum=> j _; apply: lerD; last exact (bs j).
  by apply: ler_sum=> i _; exact ((rows j).1 (lift ord0 i)).
rewrite !sumr_const !card_ord -(mulr_natr _ m) -(mulr_natr (2*E) m) /aer_gradient_factor.
by rewrite (_ : (2*E * m%:R + 2*E) * m%:R = m%:R*(m%:R*2+2)*E) //; ring.
Qed.
End GradientData.
