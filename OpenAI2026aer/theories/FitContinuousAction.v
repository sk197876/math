(** OpenAI (2026), Lemma 7.1. Integrating continuous complex fields on compact carriers *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitContinuousAction.
Variables (R : realType) (X : metricType R).
Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation N := (@complex_modulus R).
Local Notation re := (@ComplexScalars.re R).
Local Notation im := (@ComplexScalars.im R).
Local Notation law := (ComplexScalars.laws R).
Local Notation c := (@aer_fit_complex R).

Local Notation line := (real_line_metric R).
Local Notation rc f := (continuous (f : X -> line)).


(** Source for [aer_fit_complex_field]: blueprint eq:ce:moment.
    Continuity is imposed on the two scalar components. *)
Definition aer_fit_complex_field (f : X -> C) :=
  rc (fun x => re (f x)) /\ rc (fun x => im (f x)).
Local Notation ct := aer_fit_complex_field.

(** Source for [aer_fit_field_scalar]: blueprint eq:ce:moment.
    Regard a real continuous test as complex-valued. *)
Lemma aer_fit_field_scalar f : rc f -> ct (fun x => emb (f x)).
Proof.
move=> cf; split.
- have same : (fun x => re (emb (f x))) = f by apply: funext=> x; rewrite re_embed.
  by rewrite same.
have same : (fun x => im (emb (f x))) = (fun _ => 0) by apply: funext=> x; rewrite im_embed.
by rewrite same; move=> x; exact: cvg_cst.
Qed.

(** Source for [aer_fit_field_product]: blueprint eq:ce:moment.
    Products preserve continuity of the two coordinates. *)
Lemma aer_fit_field_product f g :
  ct f -> ct g -> ct (fun x => f x*g x).
Proof.
move=> [fr fi] [gr gi].
have product (u v : X -> R) (cu : rc u) (cv : rc v) : rc (fun x => u x*v x)
  by move=> x; exact (@continuousM R X u v x (cu x) (cv x)).
split.
- have same : (fun t => re (f t*g t)) =
      (fun t => re (f t)*re (g t)-im (f t)*im (g t))
    by apply: funext=> t; rewrite re_mul.
  rewrite same=> x.
  exact (@continuousB R R^o X _ _ x (product _ _ fr gr x) (product _ _ fi gi x)).
have same : (fun t => im (f t*g t)) =
    (fun t => re (f t)*im (g t)+im (f t)*re (g t))
  by apply: funext=> t; rewrite im_mul.
rewrite same=> x.
exact (@continuousD R R^o X _ _ x (product _ _ fr gi x) (product _ _ fi gr x)).
Qed.

Variable m : nat.
Local Notation E := (R_n R m).
Local Notation L := {ffun 'I_m -> int}.
Local Notation P := (@aer_fit_character R m).
Local Notation p := (@aer_fit_phase R).

(** Source for [aer_fit_field_character]: blueprint eq:ce:moment.
    Each character is a finite product of continuous functions
    of single coordinates. *)
Lemma aer_fit_field_character (h : X -> E) k :
  (forall i, rc (fun x => h x i)) -> ct (fun x => P k (h x)).
Proof.
move=> hc.
pose u (i : 'I_m) x := p (((k i)%:~R:R)*h x i).
have same : (fun x => P k (h x)) = (fun x => \prod_(i<m) u i x)
  by apply: funext=> x; exact (aer_fit_character_factor k (h x)).
rewrite same.
have holds (i : 'I_m) : ct (u i).
  have [real0 imag0] := @aer_fit_phase_continuous R ((k i)%:~R:R).
  split=> x.
  - exact (continuous_comp (hc i x) (real0 _)).
  exact (continuous_comp (hc i x) (imag0 _)).
elim: (index_enum [the finType of 'I_m])=> [|i D ih].
- have empty : (fun x => \prod_(i <- [::]) u i x) = (fun _ : X => (1:C))
    by apply: funext=> x; rewrite big_nil.
  by rewrite empty; split=> x; exact: cvg_cst.
have cons : (fun x => \prod_(j <- i :: D) u j x) =
    (fun x => u i x*\prod_(j <- D) u j x)
  by apply: funext=> x; rewrite big_cons.
by rewrite cons; exact (aer_fit_field_product (holds i) ih).
Qed.

Variables (mu : set X -> \bar R) (mass : R) (K : set X).
Hypotheses (hm : is_measure mu) (hr : is_radon_measure mu) (total : mu setT = mass%:E)
  (compactK : compact K) (carried : mu (~` K) = 0%E).
Local Notation action := (@aer_fit_measure_action R X mu).

(** Source for [aer_fit_field_integral]: blueprint eq:ce:moment.
    Integrate each coordinate on the same compact carrier. *)
Lemma aer_fit_field_integral f :
  ct f -> exists z, action f z.
Proof.
move=> [fr fi].
have [a ar] := @compact_carried_continuous_integral_exists R X mu hm hr mass total
  K compactK carried _ fr.
have [b bi] := @compact_carried_continuous_integral_exists R X mu hm hr mass total
  K compactK carried _ fi.
exists (c a b); by split; rewrite ?aer_fit_complex_real ?aer_fit_complex_imaginary.
Qed.

(** Source for [aer_fit_field_frequencies]: blueprint eq:ce:moment.
    The weighted pushforward has a coefficient at every lattice
    point without any regularity of the support. *)
Lemma aer_fit_field_frequencies (h : X -> E) q :
  (forall i, rc (fun x => h x i)) -> ct q ->
  exists a, aer_fit_frequencies action h q a.
Proof.
move=> hc qc.
have each k := aer_fit_field_integral (aer_fit_field_product qc
  (@aer_fit_field_character h (-k) hc)).
have [a ha] := choice each.
by exists a.
Qed.
End FitContinuousAction.
