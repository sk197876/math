(** OpenAI (2026), Lemma 7.1. Vector-valued graphs from Fourier coefficients *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitPhase FitPhaseRemainder FitLaplacian FitIncrement FitDirectional
  FitIteration FitEvaluation FitSmooth FitJetBound GluedJet GluedJetSum.
From Federer Require Import FiniteCoordinates ComplexScalarCoordinateBounds Hom NormDifferentialUP
  NormDifferentialLocal NormClassOneUP NormRegularity NormPartialDerivative
  CoordinateClassSuccessor NormDifferentialFiniteCalculus NormClassHigherFields.
From Federer Require Import EuclideanInnerProduct InnerNorm EuclideanCoordinateMetric.
From Federer Require Import GrassmannAbbreviations EuclideanCoordinateTopology HilbertFormCompactness NormOpenDomainLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitVector.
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


(** Source for [aer_fit_vector]: blueprint ce:fit.
    Take the real coordinates in the vertical basis. *)
Definition aer_fit_vector (a : field) (x : E) :=
  [ffun i => re (V (a i) x)].
Local Notation vec := aer_fit_vector.

(** Source for [aer_fit_vector_sum]: blueprint ce:fit.
    The coordinate vector is the finite sum of its components. *)
Lemma aer_fit_vector_sum (a : field) x :
  vec a x = \sum_(i<l) term a i x.
Proof.
rewrite -{1}(euclidean_coordinate_expansion (vec a x)).
by apply: eq_bigr=> i _; rewrite /vec ffunE.
Qed.

(** Source for [aer_fit_vector_difference]: blueprint ce:fit.
    The subtraction of two graphs is coefficientwise. *)
Lemma aer_fit_vector_difference t a b A B x :
  0 <= t -> S t a A -> S t b B -> vec (diff a b) x = vec a x-vec b x.
Proof.
move=> tp ac bc; apply/ffunP=> i.
by rewrite /vec !ffunE (aer_fit_value_subtract x tp (ac i) (bc i))
  (complex_re_add law) re_neg.
Qed.

(** Source for [aer_fit_vector_jet]: blueprint ce:fit.
    Sum the scalar jet estimates at unit scale. *)
Theorem aer_fit_vector_jet k a A :
  S k.+2%:Z a A -> jet setT (vec a) k 1 (l%:R*A).
Proof.
move=> ac.
have full x (_ : @setT E x) := norm_full_domain_interior NO x.
have unit i : NY (e i) <= 1 by rewrite euclidean_coordinate_unit_norm.
have each i (_ : i \in index_enum [the finType of 'I_l]) :
    jet setT (term a i) k 1 A.
  exact (@aer_fit_jet_bound R m Y NY gy (e i) (unit i) k _ _ (ac i)).
have bound := @aer_glued_jet_sum R E Y NO NY gE gy setT k 1
  [the eqType of 'I_l] (fun i => term a i) A
  (index_enum [the finType of 'I_l]) full each.
have count : size (index_enum [the finType of 'I_l]) = l
  by rewrite /index_enum unlock -enumT size_enum_ord.
rewrite count in bound.
by apply: (aer_glued_jet_eq bound)=> x _; rewrite aer_fit_vector_sum.
Qed.

(** Source for [aer_fit_vector_column]: blueprint ce:fit.
    The derivative in a coordinate direction is obtained
    by applying its multiplier to every component. *)
Theorem aer_fit_vector_column a A x :
  S 2 a A -> exists H : Hom E Y,
    has_norm_differential NO NY setT (vec a) x H /\
    forall i, H (basis i) = vec (fun j => d i (a j)) x.
Proof.
move=> ac.
have unit i : NY (e i) <= 1 by rewrite euclidean_coordinate_unit_norm.
have each i := @aer_fit_real_differential R m Y NY gy (e i) (unit i) _ _ x (ac i).
have [F cols] := choice each.
exists (\sum_i F i); split.
- have df := @norm_differential_finite_sum R E Y NO NY gE gy setT x
    [the finType of 'I_l] predT (fun i => term a i) F
    (norm_full_domain_interior NO x) (fun i _ => (cols i).1).
  apply: (norm_differential_domain_agreement gE _ df)=> y _.
  rewrite aer_fit_vector_sum.
  by elim/big_rec2: _=> [|i z v _ <-].
move=> i.
have same : (\sum_j F j) (basis i) = \sum_j F j (basis i)
  by elim/big_rec2: _=> [|j z v _ <-]; rewrite ?hom_addE ?hom_zeroE.
rewrite same aer_fit_vector_sum; apply: eq_bigr=> j _.
have one : (1:int) <= 2 by [].
have low := aer_fit_wiener_order one (le_refl _) (ac j).
by rewrite (cols j).2 /aer_fit_real_field (aer_fit_directional_value _ _ low)
  aer_fit_directional_basis.
Qed.
End FitVector.
