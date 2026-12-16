(** OpenAI (2026), Lemma 7.1. Refining a rectangular grid of sample points *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitCircleWeight FitGrid.
From Federer Require Import GrassmannAbbreviations RealTrigonometryUP
  CircularTrigonometryUP CircularTrigonometrySealed.
From OpenAI2026aer Require Import FitPhase FitSumExistence FitSum FitSynthesis
  FitTensor FitProductLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.
From OpenAI2026aer Require Import FitCharacter FitFejer FitSamples FitRecovery.

Section FitRefinement.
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

Local Notation G := (@aer_fit_grid m).
Local Notation W := (@aer_fit_wiener R m).
Local Notation W1 := (@aer_fit_circle_weight R).
Local Notation E := (R_n R m).
Local Notation P := (@aer_fit_phase R).
Local Notation complete := (@complex_scalar_norm_complete R).
Local Notation abs := (@aer_fit_absolute R _ CR N).
Local Notation sum := (@aer_fit_sum R _ CR N).
Local Notation mode := (fun (k : int) (x : R) => P (k%:~R*x)).
Local Notation circle a := (@aer_fit_synthesis R _ R a mode).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation phase := (@aer_fit_character R m).
Local Notation sample := (@aer_fit_sample R).
Local Notation F0 n := {ffun 'I_m -> 'I_n}.

Local Notation len := (pi+pi).
Local Notation node := (@aer_fit_node R m).
Local Notation cube := (@aer_fit_cube R m).
Local Notation trig := (@CircularTrigonometry.laws R).
Local Notation basic := (circular_trig_basic trig).
Local Notation pp := (real_trigonometry_pi_positive basic).


(** Source for [aer_fit_refined_index]: blueprint eq:ce:inverse.
    Number the subintervals of the refined partition from left to right. *)
Lemma aer_fit_refined_index n p (i : 'I_n) (j : 'I_p) :
  (i* p+j < n* p)%N.
Proof.
have hi : (i.+1* p <= n* p)%N := leq_mul (ltn_ord i) (leqnn _).
by apply: leq_trans _ hi; rewrite mulSnr ltn_add2l.
Qed.

(** Source for [aer_fit_refine]: blueprint eq:ce:inverse.
    Refine each of the coordinate intervals into [p] equal parts. *)
Definition aer_fit_refine n p (x : F0 n * F0 p) : F0 (n* p)%N :=
  [ffun h => Ordinal (aer_fit_refined_index (x.1 h) (x.2 h))].
Local Notation refine := aer_fit_refine.

(** Source for [aer_fit_refine_bijective]: blueprint eq:ce:inverse.
    Euclidean division recovers both indices of each coordinate. *)
Lemma aer_fit_refine_bijective n p :
  (0 < p)%N -> bijective (@refine n p).
Proof.
move=> pp0.
have inj : injective (@refine n p).
  move=> [i j] [k l] same.
  have hit h : (i h* p+j h = k h* p+l h)%N.
    by have := congr1 (fun z : F0 (n* p)%N => (z h : nat)) same; rewrite /refine !ffunE.
  have ik : i = k.
    apply/ffunP=> h; apply/val_inj=> /=.
    by have := congr1 (fun z => (z %/ p)%N) (hit h);
       rewrite !divnMDl // !divn_small ?addn0.
  have jl : j = l.
    apply/ffunP=> h; apply/val_inj=> /=.
    by have := congr1 (fun z => (z %% p)%N) (hit h);
       rewrite !modnMDl !modn_small.
  by rewrite ik jl.
apply: inj_card_bij inj _.
by rewrite card_prod !card_ffun !card_ord expnMn.
Qed.

(** Source for [aer_fit_refine_sample]: blueprint eq:ce:inverse.
    The displacement from the coarse midpoint is the second
    sample divided by the first grid size. *)
Lemma aer_fit_refine_sample n p (i : 'I_n) (j : 'I_p) :
  sample (Ordinal (aer_fit_refined_index i j)) = sample i + sample j/n%:R.
Proof.
have np : (n%:R:R) != 0 by rewrite pnatr_eq0 -lt0n; exact (leq_ltn_trans (leq0n _) (ltn_ord i)).
have pp0 : (p%:R:R) != 0 by rewrite pnatr_eq0 -lt0n; exact (leq_ltn_trans (leq0n _) (ltn_ord j)).
rewrite /aer_fit_sample /= natrM natrD natrM invfM [(_%:R:R)^-1*(_%:R:R)^-1]mulrC.
apply: (mulIf np); rewrite !mulrDl !mulrA !divfK //.
apply: (mulIf pp0); rewrite !mulrDl !divfK //.
ring.
Qed.

(** Source for [aer_fit_refine_node]: blueprint eq:ce:inverse.
    The displacement estimate holds in every coordinate. *)
Lemma aer_fit_refine_node n p (i : F0 n) (j : F0 p) h :
  `|node (refine (i,j)) h - node i h| <= pi/n%:R.
Proof.
have np : 0 < (n%:R:R) by rewrite ltr0n; exact (leq_ltn_trans (leq0n _) (ltn_ord (i h))).
rewrite /node /refine !ffunE aer_fit_refine_sample addrAC subrr add0r normrM normfV
  (ger0_norm (ltW np)).
have pos : 0 <= (n%:R:R)^-1 by rewrite invr_ge0 (ltW np).
exact (ler_wpM2r pos (ltW (@aer_fit_sample_inside R p (j h)))).
Qed.
End FitRefinement.
