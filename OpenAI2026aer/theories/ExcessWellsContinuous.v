(** OpenAI (2026), Section 5.3.
    Continuity in the height and the positive radius. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype ring lra.
From Federer Require Import Hom Bilinear InnerMetric InnerNorm InnerNormInequalities
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  InnerProductUP InnerProductLaws InnerCauchy RealNormUP RealMetricBackground
  NormDifferentialUP NormHigherCurveDerivativeUP NormClassOneUP NormRegularity NormRegularityOperations
  NormDifferentialLinear NormDifferentialArithmetic NormDifferentialDirectional
  NormDifferentialBilinearProduct NormRegularityBilinear NormBoundedBilinearUP
  NormDifferentialScalarProduct NormBoundedLinearTopology ProductInnerDifferential
  ContinuousMultilinearUP ContinuousMultilinearSealed NormClassHigherScalarQuotient
  ScalarCoefficients RealCurveDerivativeUP RealCurvePolynomialDerivatives.

From OpenAI2026aer Require Import HeightCalculus ExcessMix
  ExcessWells ExcessWellsRate.
From Federer Require Import TopologicalProductMaps InnerNormedTopology.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessWellsContinuous.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation H := (Hom E R^o).
Local Notation T := (Hom E E).
Local Notation mix := (@aer_excess_mix R).
Local Notation line := (real_line_metric R).
Local Notation domain := (X * line)%type.
Local Notation M := (@aer_excess_moment R n).
Local Notation rate := (@aer_excess_moment_rate R n).
Local Notation sq b z := (N (z-b)^+2).
Local Notation cont := (fun (f : domain -> line) =>
  forall p : domain, 0 < p.2 -> f @ p --> f p).

Local Lemma excess_well_continuous (b : E) :
    continuous (fun p : domain => (sq b p.1 : line)).
Proof.
have first := @first_projection_continuous X line.
have h : continuous (fun p : domain => (p.1-b : X)).
  by move=> p; apply: cvgB; [exact (@first p)|exact: cvg_cst].
have c : continuous (fun z : X => (N z : line)) := norm_continuous.
have norm0 : continuous (fun p : domain => (N (p.1-b) : line)).
  move=> p; exact (@continuous_comp domain X line _ _ p (h p) (c _)).
have id : (fun p : domain => sq b p.1) =
    (fun p : domain => N (p.1-b)*N (p.1-b)) by apply: funext=> p; rewrite expr2.
by rewrite id; move=> p; apply: cvgM; exact (norm0 p).
Qed.

(** Source for [aer_excess_moment_continuous]: blueprint eq:ex:moment.
    This is joint continuity for every positive radius. *)
Theorem aer_excess_moment_continuous (W : seq E) :
    uniq W -> cont (fun p => M p.2 W p.1).
Proof.
elim: W=> [|b U ih] uq.
- have id : (fun p : domain => M p.2 [::] p.1) =
      (fun p : domain => p.2* p.2) by apply: funext=> p; rewrite /= expr2.
  by rewrite id=> p sp; apply: cvgM; exact (@second_projection_continuous X line p).
move=> p sp.
have pos := @aer_excess_well_denominator R n p.2 sp b U p.1 uq.
have f := ih (andP uq).2 p sp.
have g := @excess_well_continuous b p.
rewrite /= /aer_excess_mix.
apply: cvgM; last exact f.
apply: cvgM; first exact g.
by apply: cvgV; [exact (lt0r_neq0 pos)|apply: cvgD].
Qed.

(** Source for [aer_excess_moment_rate_continuous]: blueprint
    eq:ex:moment-derivative. This supplies the joint
    continuity hypothesis in the moving Gaussian test. *)
Theorem aer_excess_moment_rate_continuous (W : seq E) :
    uniq W -> cont (fun p => rate p.2 W p.1).
Proof.
move=> uq p sp.
have id : (fun p : domain => rate p.2 W p.1) =
    (fun p : domain => 2/(p.2*(p.2* p.2))*(M p.2 W p.1*M p.2 W p.1)).
  by apply: funext=> p0; rewrite /aer_excess_moment_rate exprS !expr2.
rewrite [rate p.2 W p.1](_ : rate p.2 W p.1 = 2/(p.2*(p.2* p.2))*(M p.2 W p.1*M p.2 W p.1)); last exact (congr1 (fun k => k p) id).
rewrite id.
have cp := @second_projection_continuous X line p.
have cm := @aer_excess_moment_continuous W uq p sp.
apply: cvgM; last by apply: cvgM.
apply: cvgM; first exact: cvg_cst.
apply: cvgV; first exact (lt0r_neq0 (mulr_gt0 sp (mulr_gt0 sp sp))).
by apply: cvgM=> //; apply: cvgM.
Qed.
End ExcessWellsContinuous.
