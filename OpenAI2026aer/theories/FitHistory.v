(** OpenAI (2026), Lemma 7.1. Representatives at every subsequent scale *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitPhase FitPhaseRemainder FitLaplacian FitIncrement FitDirectional
  FitIteration FitEvaluation FitSmooth FitJetBound GluedJet GluedJetSum
  FitConjugate FitStar FitRealPart FitValueSum FitVector.
From Federer Require Import FiniteCoordinates ComplexScalarCoordinateBounds Hom NormDifferentialUP
  NormDifferentialLocal NormClassOneUP NormRegularity NormPartialDerivative
  CoordinateClassSuccessor NormDifferentialFiniteCalculus NormClassHigherFields.
From Federer Require Import EuclideanInnerProduct InnerNorm EuclideanCoordinateMetric HilbertFormCompactness.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitHistory.
Variables (R : realType) (m : nat).
Local Notation L := {ffun 'I_m -> int}.
Local Notation nu k i := (((k : L) i)%:~R : R).
Local Notation F := (@aer_fit_frequency R m).
Local Notation w := (@aer_fit_weight R m).
Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation CR := (restricted_space emb C^o).
Local Notation ii := (ComplexScalars.ii R).
Local Notation N := (@complex_modulus R).
Local Notation gn := (@complex_modulus_real_norm R).
Local Notation wp := (@aer_fit_weight_positive R m).
Local Notation coeff := (L -> C).

Local Notation W := (@aer_fit_wiener R m).
Local Notation complete := (@complex_scalar_norm_complete R).
Local Notation sum := (@aer_fit_sum R _ CR N).
Local Notation mul := (@aer_fit_multiply R m).
Local Notation E := (R_n R m).
Local Notation P := (@aer_fit_character R m).
Local Notation V := (@aer_fit_function R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation NO := (inner_norm ip).
Local Notation d := (@aer_fit_differentiate R m).
Local Notation phase := (@aer_fit_phase R).
Local Notation freq k h := (\sum_(i<m) nu k i*(h : E) i).
Local Notation dir := (@aer_fit_direction R m).
Local Notation re := (@ComplexScalars.re R).
Local Notation law := (ComplexScalars.laws R).
Local Notation gE := (inner_norm_real_norm ip).
Local Notation D := (@aer_fit_directional R m).
Variable l : nat.
Local Notation Y := (R_n R l).
Local Notation NY := (inner_norm (@euclidean_inner_productP R l)).
Local Notation gy := (inner_norm_real_norm (@euclidean_inner_productP R l)).
Local Notation field := ('I_l -> coeff).
Local Notation S := (@aer_fit_system R m 'I_l).
Local Notation diff a b := (fun j k => a j k-b j k).
Local Notation basis := (@coordinate_basis R m).
Local Notation e := (@coordinate_basis R l).
Local Notation term a i := (@aer_fit_real_field R m Y (e i) (a i)).
Local Notation jet := (@aer_glued_jet R E Y NO NY gE gy).

Local Notation vec := (fun a z => (@aer_fit_vector R m l a z : Y)).
Local Notation star := (@aer_fit_conjugate R m).
Local Notation Re := (@aer_fit_real_part R m).
Local Notation zero := (fun _ : L => (0:C)).
Local Notation real := (fun a : field => forall i, star (a i) = a i).
Local Notation plus a b := (fun i k => a i k+b i k).
Variables (T : int) (p : R).


(** Source for [aer_fit_scale_control]: blueprint ce:fit.
    Carry a representation at every smaller positive scale.
    Earlier increments then need to be rescaled only once. *)
Definition aer_fit_scale_control (x : E) (t : R) (f : E -> Y) (M : R) :=
  forall s, 0 < s -> s <= t -> exists a, [ /\ S T a M, real a &
    forall z, NO z <= p -> f (x+s *: z) = f x+s *: vec a z ].
Local Notation ctl := aer_fit_scale_control.

(** Source for [aer_fit_scale_supply]: blueprint ce:fit.
    Record the uniform scalar change of scale with a fixed
    constant for all centres and ratios. *)
Definition aer_fit_scale_supply (K : R) :=
  forall a A y (s : R), W T a A -> 0 < s -> s <= 1 ->
    exists b, W T b (K*A) /\
      forall z, NO z <= p -> emb s*V b z = V a (y+s *: z)-V a y.

Hypothesis tp : 0 <= T.

(** Source for [aer_fit_real_value]: blueprint ce:fit.
    The real projection of the coefficients does not
    alter the real part of the expansion. *)
Lemma aer_fit_real_value a A x :
  W T a A -> re (V (Re a) x) = re (V a x).
Proof.
move=> ac.
have bc := aer_fit_conjugate_bound ac.
rewrite /Re (aer_fit_value_scale _ _ tp (aer_fit_wiener_add ac bc))
  (aer_fit_value_add x tp ac bc) (aer_fit_conjugate_value x tp ac).
rewrite re_mul re_embed im_embed mul0r subr0 (complex_re_add law) re_conjugate.
by rewrite mulrDr -mulrDl -splitr mul1r.
Qed.

(** Source for [aer_fit_scale_zero]: blueprint ce:fit.
    The initial horizontal plane has zero cost. *)
Lemma aer_fit_scale_zero x t : ctl x t (fun _ => 0) 0.
Proof.
move=> s sp st; exists (fun _ : 'I_l => zero); split.
- move=> i; exact: aer_fit_wiener_zero.
- move=> i; exact: aer_fit_star_zero.
move=> z hit.
have eqn : vec (fun _ : 'I_l => zero) z = 0.
  by apply/ffunP=> i; rewrite /vec !ffunE aer_fit_value_zero re_zero.
by rewrite eqn scaler0 addr0.
Qed.

(** Source for [aer_fit_scale_add]: blueprint ce:fit.
    Costs add for two graphs with representatives on the
    same range of scales. *)
Lemma aer_fit_scale_add x t f g A B :
  ctl x t f A -> ctl x t g B -> ctl x t (fun y => f y+g y) (A+B).
Proof.
move=> fc gc s sp st.
have [a [ac ar av]] := fc _ sp st.
have [b [bc br bv]] := gc _ sp st.
exists (plus a b); split.
- move=> i; exact (aer_fit_wiener_add (ac i) (bc i)).
- move=> i; by rewrite aer_fit_star_add ar br.
move=> z hit.
have eqn : vec (plus a b) z = vec a z+vec b z.
  apply/ffunP=> i; rewrite /vec !ffunE.
  by rewrite (aer_fit_value_add z tp (ac i) (bc i)) (complex_re_add law).
by rewrite (av z hit) (bv z hit) eqn scalerDr addrACA.
Qed.

(** Source for [aer_fit_scale_increment]: blueprint ce:fit.
    A correction added on a given fitting scale contributes
    the same upper bound to all later scaled norms. *)
Theorem aer_fit_scale_increment x t a A K :
  aer_fit_scale_supply K -> 0 < t -> S T a A ->
  ctl x t (fun y => t *: vec a (t^-1 *: (y-x))) (K*A).
Proof.
move=> avail pos ac s sp st.
have ne := lt0r_neq0 pos.
pose u := s/t.
have up : 0 < u by rewrite /u divr_gt0.
have small : u <= 1 by rewrite /u ler_pdivrMr // mul1r.
have [b each] := choice (fun i => avail _ _ 0 _ (ac i) up small).
exists (fun i => Re (b i)); split.
- move=> i; exact (aer_fit_real_part_bound (each i).1).
- move=> i; exact: aer_fit_real_part_real.
move=> z hit.
have eqn : u *: vec (fun i => Re (b i)) z = vec a (u *: z)-vec a 0.
  apply/ffunP=> i; rewrite /vec !ffunE.
  have val := congr1 re ((each i).2 z hit).
  rewrite add0r re_mul re_embed im_embed mul0r subr0 (complex_re_add law) re_neg in val.
  by rewrite (aer_fit_real_value z (each i).1).
rewrite [x+s *: z]addrC addrK subrr scaler0 scalerA mulrC -/u.
have step : s = t*u by rewrite /u mulrC divfK.
rewrite [s in RHS]step -scalerA eqn scalerBr.
by rewrite [in RHS]addrC subrK.
Qed.
End FitHistory.
