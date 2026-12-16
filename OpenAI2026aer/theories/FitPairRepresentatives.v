(** OpenAI (2026), Lemma 7.1. The larger fit in the coordinates of the smaller one *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitPhase FitPhaseRemainder FitLaplacian FitIncrement FitDirectional
  FitIteration FitEvaluation FitSmooth FitJetBound GluedJet GluedJetSum
  FitConjugate FitStar FitRealPart FitValueSum.
From Federer Require Import FiniteCoordinates ComplexScalarCoordinateBounds Hom NormDifferentialUP
  NormDifferentialLocal NormClassOneUP NormRegularity NormPartialDerivative
  CoordinateClassSuccessor NormDifferentialFiniteCalculus NormClassHigherFields.
From Federer Require Import EuclideanInnerProduct InnerNorm EuclideanCoordinateMetric.
From Federer Require Import GrassmannAbbreviations.
From OpenAI2026aer Require Import FitIdentity FitMonomial FitResolvent FitProjectionComplex.
From Federer Require Import InnerNormInequalities.
From OpenAI2026aer Require Import FitCellScale FitPairTranslation FitHistory.
From Federer Require Import HilbertFormCompactness.
From OpenAI2026aer Require Import FitVector.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitPairRepresentatives.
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
Local Notation gE := (inner_norm_real_norm ip).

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

Local Notation vec := (@aer_fit_vector R m l).
Local Notation star := (@aer_fit_conjugate R m).
Local Notation Re := (@aer_fit_real_part R m).
Local Notation zero := (fun _ : L => (0:C)).
Local Notation real := (fun a : field => forall i, star (a i) = a i).
Local Notation plus a b := (fun i k => a i k+b i k).
Variable T : int.
Hypothesis tp : 0 <= T.
Local Notation cst := (@aer_fit_constant R m).
Local Notation law := (ComplexScalars.laws R).
Variables (D r t p : R) (x y : E) (b : Y).
Local Notation rho := (D^-1).
Local Notation rad i := (((i:nat)%:R:R)*rho).
Local Notation s := (D*t).
Local Notation shift := (s^-1 *: (y-x)).
Local Notation ctl := (@aer_fit_scale_control R m l T p).
Hypotheses (dp : 0 < D) (t0 : 0 < t) (lo : t <= r) (hi : r <= 2*t)
  (near : NO (x-y) <= r) (room : rad 128%N < p).


(** Source for [aer_fit_pair_representatives]: blueprint eq:ce:overlap.
    Use the bound on the old graph at the smaller scale.
    Moving the centre by at most two radii leaves enough
    room to represent it on the comparison ball. *)
Theorem aer_fit_pair_representatives (f : E -> Y) A B :
  ctl x (D*r) f A -> NY (s^-1 *: (f x-b)) <= B ->
  exists a, [ /\ S T a (A+B), real a &
    forall z, NO z <= rad 80%N -> f (y+s *: z) = b+s *: (vec a z : Y) ].
Proof.
move=> control value.
have sp := mulr_gt0 dp t0.
have ne := lt0r_neq0 sp.
have rp : 0 < rho by rewrite invr_gt0.
have [u [uc ur repr]] := control _ sp (ler_wpM2l (ltW dp) lo).
have [a [ac ar shifted]] := @aer_fit_pair_translation R m l T tp
  u shift _ A B uc ur value.
exists a; split=> // z small.
have move0 : NO shift <= rad 2%N.
  rewrite (@aer_fit_cell_radius R m D t x dp t0) -[y-x]opprB inner_normN.
  exact (le_trans near hi).
have narrow : NO (shift+z) <= p.
  apply: le_trans (inner_norm_triangle ip _ _) _.
  apply: le_trans (lerD move0 small) _; apply: le_trans _ (ltW room).
  by rewrite -mulrDl ler_pM2r // -natrD ler_nat.
have center : x+s *: (shift+z) = y+s *: z.
  by rewrite scalerDr scalerA (mulfV ne) scale1r addrA [x+_]addrC subrK.
rewrite -center (repr _ narrow) shifted [in RHS]scalerDr scalerA (mulfV ne) scale1r.
by rewrite [in RHS]addrCA [b+(f x-b)]addrC subrK addrC.
Qed.
End FitPairRepresentatives.
