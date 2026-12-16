(** OpenAI (2026), Lemma 7.1. The derivative multiplier on a finite mesh *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitCircleWeight FitGrid.
From Federer Require Import GrassmannAbbreviations FiniteCoordinates RealTrigonometryUP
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
From OpenAI2026aer Require Import FitCharacter FitFejer FitSamples FitRecovery FitRefinement FitMesh FitCycle FitCycleSum FitPhaseRemainder.

Section FitCycleDerivative.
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
Local Notation basis := (@coordinate_basis R m).
Local Notation step n := (len/n%:R).
Local Notation cycle := (@aer_fit_cycle m).
Local Notation shifted n i x := (x+step n *: basis i).
Local Notation moment f k := (fun x => f x*phase (-k) x).
Local Notation frequency i k := (ii*emb (nu k i)).
Local Notation scale n := (emb (step n)).


(** Source for [aer_fit_mesh_scale]: blueprint eq:ce:inverse.
    The mean commutes with complex scalar multiplication. *)
Lemma aer_fit_mesh_scale n z f :
  avg n (fun x => z*f x) = z*avg n f.
Proof. by rewrite /avg -mulr_sumr mulrA. Qed.

(** Source for [aer_fit_mesh_derivative_error]: blueprint eq:ce:inverse.
    A quadratic remainder at the nodes bounds the difference
    between the averaged finite difference and derivative. *)
Lemma aer_fit_mesh_derivative_error n i k f g B :
  (0 < n)%N -> pi/n%:R <= pi/2 ->
  (forall x, pi/2 <= `|(x : E) i| -> f x = (0:C)) ->
  (forall x, cube x -> N (f (shifted n i x)-f x-scale n*g x) <= B*(step n)^+2) ->
  N ((P (nu k i*step n)-1)*avg n (moment f k)-scale n*avg n (moment g k))
    <= B*(step n)^+2.
Proof.
move=> np close off rem.
rewrite -(aer_fit_mesh_increment k np close off) -aer_fit_mesh_scale -aer_fit_mesh_shift.
apply: aer_fit_mesh_bound np _=> x cx.
rewrite mulrA -mulrBl complex_modulus_mul aer_fit_character_modulus mulr1.
exact (rem _ cx).
Qed.

(** Source for [aer_fit_mesh_frequency_error]: blueprint eq:ce:inverse.
    The increment of the character has the desired first derivative
    and a quadratic remainder with explicit frequency dependence. *)
Lemma aer_fit_mesh_frequency_error i k (h : R) a A :
  0 <= h -> N a <= A ->
  N ((P (nu k i*h)-1-emb h*frequency i k)*a) <=
    (4* `|nu k i|^+2*A)*h^+2.
Proof.
move=> hp ac.
have same : emb h*frequency i k = emb (nu k i*h)*ii by rewrite rmorphM; ring.
have le := aer_fit_phase_remainder (nu k i*h).
rewrite normrM (ger0_norm hp) exprMn mulrA in le.
rewrite same complex_modulus_mul.
apply: le_trans (ler_wpM2r (complex_modulus_ge0 a) le) _.
rewrite [4*_ *A*_]mulrAC.
apply: (ler_wpM2l _ ac); by rewrite !mulr_ge0 ?sqr_ge0 ?ler0n.
Qed.

(** Source for [aer_fit_mesh_derivative]: blueprint eq:ce:inverse.
    Divide the combined remainder by the mesh size. *)
Theorem aer_fit_mesh_derivative n i k f g A B :
  (0 < n)%N -> pi/n%:R <= pi/2 ->
  (forall x, pi/2 <= `|(x : E) i| -> f x = (0:C)) ->
  (forall x, cube x -> N (f (shifted n i x)-f x-scale n*g x) <= B*(step n)^+2) ->
  (forall x, cube x -> N (f x) <= A) ->
  N (avg n (moment g k)-frequency i k*avg n (moment f k))
    <= (4* `|nu k i|^+2*A+B)*step n.
Proof.
move=> np close off rem bd.
have hp : 0 < step n by rewrite divr_gt0 ?ltr0n //; exact (addr_gt0 pp pp).
have ac : N (avg n (moment f k)) <= A.
  apply: aer_fit_mesh_bound np _=> x cx.
  by rewrite complex_modulus_mul aer_fit_character_modulus mulr1; exact (bd x cx).
have err1 := aer_fit_mesh_derivative_error k np close off rem.
have err2 := aer_fit_mesh_frequency_error i k (ltW hp) ac.
pose u := (P (nu k i*step n)-1)*avg n (moment f k).
have same : (P (nu k i*step n)-1-scale n*frequency i k)*avg n (moment f k) =
    u-scale n*(frequency i k*avg n (moment f k)) by rewrite /u mulrBl -[scale n * _ * _]mulrA.
rewrite same in err2.
pose z := avg n (moment g k).
pose w0 := frequency i k*avg n (moment f k).
have eqn : scale n*(z-w0) = (u-scale n*w0)+(scale n*z-u) by ring.
have err3 : N (scale n*z-u) <= B*(step n)^+2 by rewrite (real_seminorm_subtract gn.1).
have le := le_trans (real_seminorm_triangle gn.1 _ _) (lerD err2 err3).
have factor (a : R) : a*(step n)^+2 = step n*(a*step n) by ring.
rewrite -eqn complex_modulus_mul complex_modulus_real (ger0_norm (ltW hp)) -mulrDl
  factor (ler_pM2l hp) in le.
exact le.
Qed.
End FitCycleDerivative.
