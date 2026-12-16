(** OpenAI (2026), Lemma 7.1. Nonnegative weights with prescribed interior support *)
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
From OpenAI2026aer Require Import FitCharacter FitFejer FitSamples FitRecovery FitRefinement FitMesh FitAverage FitAction FitAverageAction FitAverageSeries FitAverageTest FitValueSum FitPatches FitAlgebra FitEvaluation FitConjugate.

Section FitAverageWeight.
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
Local Notation mul := (@aer_fit_multiply R m).
Local Notation star := (@aer_fit_conjugate R m).


(** Source for [aer_fit_interior_margin]: blueprint eq:ce:inverse.
    Choose a positive coordinate margin for the fixed point
    inside the period cube. *)
Lemma aer_fit_interior_margin x d :
  cube x -> 0 < d -> exists r, [ /\ 0 < r, r+r <= d &
    forall i, `|x i|+r+r < pi ].
Proof.
move=> cx dp.
suff h : forall D : seq 'I_m, exists r, [ /\ 0 < r, r+r <= d &
    forall i, i \in D -> `|x i|+r+r < pi ].
  have [r [rp rd room]] := h (enum 'I_m).
  exists r; split=> // i; by apply: room; rewrite mem_enum.
elim=> [|i D ih].
- exists (d/2); split; [by lra|by lra|by move=> i; rewrite in_nil].
have [r [rp rd room]] := ih.
pose s := (pi- `|x i|)/4.
have hi := cx i.
have sp : 0 < s by rewrite /s; lra.
pose q := Num.min r s.
have qp : 0 < q by rewrite /q lt_min rp sp.
have qr : q <= r by rewrite /q ge_min lexx.
have qs : q <= s by rewrite /q ge_min lexx orbT.
exists q; split=> //; first by lra.
move=> j; rewrite in_cons=> /orP[/eqP->|jd].
- rewrite /s in qs; by lra.
by have := room _ jd; lra.
Qed.

(** Source for [aer_fit_interior_weight]: blueprint eq:ce:inverse.
    Square the absolute value of a cutoff on a small box.
    Its Fourier series converges absolutely and the mean is
    strictly positive. *)
Theorem aer_fit_interior_weight x d :
  cube x -> 0 < d -> exists a A, [ /\ W 0 a A, 0 < N (a 0),
    limit (V a) (a 0),
    (forall y, cube y -> emb (N (V a y)) = V a y) &
    forall y, cube y -> V a y != 0 -> forall i, `|y i-x i| <= d ].
Proof.
move=> cx dp.
have [r [rp rd room]] := aer_fit_interior_margin cx dp.
have ok z : z \in [:: x] -> forall i, `|z i|+r+r < pi.
  by rewrite in_cons in_nil orbF=> /eqP->.
have [b [B [bc on off]]] := @aer_fit_box_union R m 0 r [:: x] rp ok.
pose a := mul b (star b).
have ac : W 0 a (B*B) := aer_fit_multiply_smooth (le_refl _) bc (aer_fit_conjugate_bound bc).
have eqn y : V a y = emb ((N (V b y))^+2).
  by rewrite /a (aer_fit_value_multiply y (le_refl _) bc (aer_fit_conjugate_bound bc))
    (aer_fit_conjugate_value y (le_refl _) bc) complex_modulus_sqr mul_conjugate.
have pos y (_ : cube y) : emb (N (V a y)) = V a y.
  by rewrite eqn complex_modulus_real ger0_norm ?sqr_ge0.
have unit : V b x = 1.
  apply: (on x cx x (mem_head _ _))=> i; by rewrite subrr normr0 (ltW rp).
have nz : V a x != 0.
  have one : N 1 = 1 by rewrite -[1](@rmorph1 _ _ emb) complex_modulus_real normr1.
  by rewrite eqn unit one expr1n rmorph1 oner_eq0.
exists a, (B*B); split=> //.
- exact (aer_fit_average_positive (le_refl _) ac pos nz).
- have same : (fun y => V a y*phase (-0) y) = V a.
    apply: funext=> y; rewrite oppr0 /phase big1 ?aer_fit_phase_zero ?mulr1 //.
    by move=> i _; rewrite ffunE mul0r.
  by have := aer_fit_average_series 0 (le_refl _) ac; rewrite same.
move=> y cy hit i.
have live : V b y != 0.
  apply/eqP=> nil; by move: hit; rewrite eqn nil (real_seminorm_zero gn.1)
    expr0n /= rmorph0 eqxx.
have [z [hz close]] := off _ cy live.
move: hz; rewrite in_cons in_nil orbF=> /eqP eq.
by rewrite -eq; exact (le_trans (ltW (close i)) rd).
Qed.
End FitAverageWeight.
