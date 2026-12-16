(** OpenAI (2026), Lemma 7.1. Computing the Fourier coefficients of a convergent series *)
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
From OpenAI2026aer Require Import FitCharacter FitFejer FitSamples FitRecovery FitRefinement FitMesh FitAverage FitAction FitAverageAction.

Section FitAverageSeries.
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

Local Notation refine := (@aer_fit_refine m).
Local Notation mass n := ((n%:R:C)^+m).
Local Notation vol n := ((n%:R:R)^+m).
Local Notation avg := (@aer_fit_mesh R m).
Local Notation limit := (@aer_fit_average R m).
Local Notation V := (@aer_fit_function R m).


(** Source for [aer_fit_average_uniform]: blueprint eq:ce:inverse.
    If for every tolerance we have a uniform approximation
    with the prescribed mean, the original function has that mean. *)
Lemma aer_fit_average_uniform f a :
  (forall e, 0 < e -> exists g, limit g a /\
    forall x, cube x -> N (f x-g x) <= e) -> limit f a.
Proof.
move=> approx e ep.
have half : 0 < e/2 by lra.
have [g [ga near]] := approx _ half.
have [n close] := ga _ half.
exists n.+1=> p le.
have np := ltnW le.
have pp0 := leq_ltn_trans (leq0n _) le.
have lo : N (avg p f-avg p g) <= e/2.
  rewrite -aer_fit_mesh_shift.
  exact (aer_fit_mesh_bound pp0 near).
have ht := real_seminorm_triangle gn.1 (avg p f-avg p g) (avg p g-a).
rewrite addrA subrK in ht.
apply: le_lt_trans ht _; rewrite [e]splitr.
by apply: le_lt_trans (lerD lo (le_refl _)) _; rewrite ltrD2l; exact (close p np).
Qed.

(** Source for [aer_fit_average_pair]: blueprint eq:ce:inverse.
    Two distinct frequencies are orthogonal on every sufficiently
    fine mesh. *)
Lemma aer_fit_average_pair k h :
  limit (fun x => phase k x*phase (-h) x) (if k == h then 1 else 0).
Proof.
have [n [np cap]] := @aer_fit_sample_size R m [fset k] h.
move=> e ep; exists n=> p le.
have enough i : 2* `|nu (k-h) i| <= p%:R.
  apply: le_trans (cap k (fset11 _) i) _; by rewrite ler_nat.
rewrite /avg.
under eq_bigr do rewrite -aer_fit_character_frequency.
rewrite (aer_fit_sample_lattice (leq_trans np le) enough) subr_eq0.
case: (k == h).
- by rewrite divff ?aer_fit_mesh_size ?(leq_trans np le) // subrr (real_seminorm_zero gn.1).
by rewrite mul0r subrr (real_seminorm_zero gn.1).
Qed.

(** Source for [aer_fit_average_polynomial]: blueprint eq:ce:inverse.
    A polynomial containing the prescribed frequency has the
    prescribed Fourier coefficient. *)
Lemma aer_fit_average_polynomial (a : coeff) (D : {fset L}) h :
  h \in D ->
  limit (fun x => (\sum_(k <- D) a k*phase k x)*phase (-h) x) (a h).
Proof.
move=> hd.
have [_ _ scale] := (@aer_fit_average_linear R m).
pose f k x := a k*(phase k x*phase (-h) x).
pose b k := a k*(if k == h then 1 else 0).
have ok k : limit (f k) (b k) := scale _ _ _ (aer_fit_average_pair k h).
have all := aer_fit_action_sum (@aer_fit_average_linear R m) D ok.
have eqn : (fun x => (\sum_(k <- D) a k*phase k x)*phase (-h) x) =
    (fun x => \sum_(k <- D) f k x).
  by apply: funext=> x; rewrite mulr_suml; apply: eq_bigr=> k _; rewrite /f mulrA.
have get : (\sum_(k <- D) b k) = a h.
  rewrite /b (big_fsetD1 _ hd) eqxx mulr1 /= [X in _+X]big1_fset ?addr0 //.
  move=> k hit _; move: hit; rewrite in_fsetD1=> /andP[ne _].
  by rewrite (negbTE ne) mulr0.
by rewrite eqn; rewrite get in all.
Qed.

(** Source for [aer_fit_average_series]: blueprint eq:ce:inverse.
    Orthogonality extends to absolutely summable coefficients
    by uniform convergence on the period cube. *)
Theorem aer_fit_average_series a t M h :
  0 <= t -> W t a M ->
  limit (fun x => V a x*phase (-h) x) (a h).
Proof.
move=> tp bd; apply: aer_fit_average_uniform=> e ep.
have abs0 := aer_fit_wiener_absolute tp bd.
have [D near] := @aer_fit_synthesis_limit R _ E a phase M
  (@aer_fit_character_modulus R m) abs0 _ ep.
pose D1 := h |` D.
exists (fun x => (\sum_(k <- D1) a k*phase k x)*phase (-h) x).
split; first exact (aer_fit_average_polynomial a (fset1U1 h D)).
move=> x cx; rewrite -mulrBl complex_modulus_mul aer_fit_character_modulus mulr1.
exact (ltW (near D1 (fsubsetU1 h D) x)).
Qed.
End FitAverageSeries.
