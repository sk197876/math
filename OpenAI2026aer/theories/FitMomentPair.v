(** OpenAI (2026), Lemma 7.1. The common mass factor in the difference of two fits *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitSynthesis FitCharacter FitLattice FitPhase FitAction RealIntegrals FitCurve FitMeasure.
From Federer Require Import ComplexScalarCoordinateBounds MeasureUP MeasureBasic
  MeasureIntegralUP MeasureIntegralUniqueness SummableRealFunctionUP SummableRealArithmetic
  LatticeL1ApproximationLaws.
From Federer Require Import GrassmannAbbreviations RealMetricBackground CompactCarriedContinuousIntegral RadonMeasureUP.
From Federer Require Import EuclideanInnerProduct InnerMetric InnerNorm EuclideanCoordinateTopology
  NormDifferentialUP NormClassOneUP NormRegularity HilbertFormCompactness.
From OpenAI2026aer Require Import BundleCut FitContinuousAction FitIntegratedSeries FitSmooth
  FitEvaluation FitScalarMode.
From OpenAI2026aer Require Import FitDyadicAction FitIntegratedArithmetic FitIntegratedMeasure FitIntegratedExtension FitMomentTransfer.
From Federer Require Import MeasureRestriction.
From OpenAI2026aer Require Import FitMomentPatch FitMomentComparison.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitMomentPair.
Variables (R : realType) (X : metricType R).
Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation N := (@complex_modulus R).
Local Notation re := (@ComplexScalars.re R).
Local Notation im := (@ComplexScalars.im R).
Local Notation law := (ComplexScalars.laws R).


Local Notation line := (real_line_metric R).
Local Notation rc f := (continuous (f : X -> line)).
Variable m : nat.
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space ip).
Local Notation W := (@aer_fit_wiener R m).
Local Notation Q := ((m+2)%:Z).
Local Notation V := (@aer_fit_function R m).
Local Notation P := (@aer_fit_character R m).
Local Notation ct := (@aer_fit_complex_field R X).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation test := (@aer_fit_scalar_test R m).
Local Notation ii := (ComplexScalars.ii R).

Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation action := (@aer_fit_measure_action R X mu).
Local Notation integrated := (@aer_fit_integrated R m X action).
Local Notation mul := (@aer_fit_multiply R m).
Local Notation pair := (@aer_fit_pair_coordinates R m X).
Variables (l : nat) (h g : X -> Y) (F G : set X) (s t : R) (c : Y -> R).
Local Notation coeff := ({ffun 'I_m -> int} -> C).
Variables (z : coeff) (v w : X -> R_n R l).
Local Notation patch := (@aer_fit_moment_patch R X m mu l).
Local Notation inside D f := (fun x => if `[<D x>] then f x else 0).
Local Notation first j := (inside F (fun x => emb (s*re (V z (h x))*v x j))).
Local Notation second j := (inside G (fun x => emb (t*re (V z (g x))*w x j))).
Local Notation source := (inside G (fun x => emb (t*c (g x)))).
Local Notation sub a b := (fun k => a k-b k).
Variables (factor lambda : R).
Hypotheses (lp : 0 <= lambda) (eqn : lambda*s = t*factor).
Local Notation common x := [ /\ F x, G x, V z (h x) = 1, V z (g x) = 1 & c (g x) = 1 ].
Local Notation hit r x := ((F x \/ G x) /\ V r (g x) != 0).
Local Notation agrees r d j := (forall x, hit r x -> common x /\
  V d (g x) = emb (factor*v x j-w x j)).


(** Source for [aer_fit_moment_identity]: blueprint eq:ce:overlap.
    The two changes of unit in the mass and the displacement
    are accounted for separately. Both first moments vanish
    off the union of the restricted cylinders. *)
Lemma aer_fit_moment_identity r d j :
  agrees r d j ->
  forall x, V r (g x) != 0 -> V d (g x)*source x = emb lambda*first j x-second j x.
Proof.
move=> same x hit0.
case: (pselect (F x \/ G x))=> [inside0|outside].
- have [[fx gx z1 z2 one] delta] := same x (conj inside0 hit0).
  rewrite (asboolT fx) (asboolT gx) delta one z1 z2 (complex_re_one law)
    !mulr1 -!rmorphM -rmorphB.
  congr (emb _); rewrite mulrA eqn; ring.
have nx : ~ F x by move=> fx; apply: outside; left.
have ny : ~ G x by move=> gx; apply: outside; right.
by rewrite (asboolF nx) (asboolF ny) !mulr0 subr0.
Qed.

Variables (A B H L0 L M0 M1 : R) (b : Y).
Hypotheses (left : patch h F s c z v A B H L0 M0)
  (right : patch g G t c z w A B H L M1)
  (rel : pair h g b) (cg : continuous g).

(** Source for [aer_fit_moment_pair]: blueprint eq:ce:overlap.
    Keep the mass and the reciprocal belonging to the
    second, possibly smaller, cell. Use the same pair for
    every cutoff in the interior estimates. *)
Theorem aer_fit_moment_pair :
  exists u a e, [ /\ W (-Q) u A, W Q a B, W Q e H, mul z (mul a e) = z &
    W (-Q) (mul z (sub u a)) L /\
    forall r d j D K, W Q r K -> W Q d D -> agrees r d j ->
      W (-Q) (mul r (mul d u)) (K*(lambda*M0+M1)) ].
Proof.
have [_ [_ [_ [_ _ _ _ [_ _ first0]]]]] := left.
have [u [a [e [uc src ac ec [inv low second0]]]]] := right.
exists u,a,e; split=> //; split=> // r d j D K rc dc same.
have refl : pair g g 0 by left=> x; rewrite add0r.
have [a0 [fa ca]] := first0 j g b rel cg.
have [b0 [fb cb]] := second0 j g 0 refl cg.
exact (@aer_fit_moment_comparison R X m mu hm g (first j) (second j) source
  r d a0 b0 u K D M0 M1 lambda lp rc dc src fa fb ca cb
  (@aer_fit_moment_identity r d j same)).
Qed.
End FitMomentPair.
