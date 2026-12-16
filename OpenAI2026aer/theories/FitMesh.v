(** OpenAI (2026), Lemma 7.1. Averages on finite grids *)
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
From OpenAI2026aer Require Import FitCharacter FitFejer FitSamples FitRecovery FitRefinement.

Section FitMesh.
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


(** Source for [aer_fit_mesh]: blueprint eq:ce:inverse.
    Average a function over the midpoints of the subcubes. *)
Definition aer_fit_mesh (n : nat) (f : E -> C) :=
  (\sum_(i : F0 n) f (node i))/mass n.
Local Notation avg := aer_fit_mesh.

(** Source for [aer_fit_mesh_size]: blueprint eq:ce:inverse.
    The denominator is strictly positive on a nonempty grid. *)
Lemma aer_fit_mesh_size n : (0 < n)%N -> mass n != 0.
Proof.
move=> np.
have same : mass n = emb (vol n) by rewrite rmorphXn rmorph_nat.
by rewrite same fmorph_eq0 lt0r_neq0 // exprn_gt0 ?ltr0n.
Qed.

(** Source for [aer_fit_mesh_inside]: blueprint eq:ce:inverse.
    Any uniform estimate on values in the cube holds for the mean. *)
Lemma aer_fit_mesh_inside n (u : F0 n -> C) M :
  (0 < n)%N -> (forall i, N (u i) <= M) ->
  N ((\sum_i u i)/mass n) <= M.
Proof.
move=> np bd.
have le : N (\sum_i u i) <= \sum_(i : F0 n) M.
  apply: le_trans (real_seminorm_sum gn.1 u) _.
  by apply: ler_sum=> i _; exact: bd.
have pos : 0 < vol n by rewrite exprn_gt0 ?ltr0n.
have same : mass n = emb (vol n) by rewrite rmorphXn rmorph_nat.
rewrite sumr_const card_ffun !card_ord -[M *+ _]mulr_natr natrX in le.
have size : N (mass n) = vol n by rewrite same complex_modulus_real (ger0_norm (ltW pos)).
rewrite -(ler_pM2r pos) -{1}size -complex_modulus_mul divfK //.
exact (aer_fit_mesh_size np).
Qed.

(** Source for [aer_fit_mesh_bound]: blueprint eq:ce:inverse.
    The mean has operator norm one. *)
Lemma aer_fit_mesh_bound n f M :
  (0 < n)%N -> (forall x, cube x -> N (f x) <= M) -> N (avg n f) <= M.
Proof.
move=> np bd; apply: aer_fit_mesh_inside np _=> i.
exact (bd _ (@aer_fit_node_inside R m n i)).
Qed.

(** Source for [aer_fit_mesh_shift]: blueprint eq:ce:inverse.
    Compare two averages in the same grid. *)
Lemma aer_fit_mesh_shift n f g :
  avg n (fun x => f x-g x) = avg n f-avg n g.
Proof. by rewrite /avg sumrB mulrBl. Qed.

(** Source for [aer_fit_mesh_constant]: blueprint eq:ce:inverse.
    All grid averages preserve the constants. *)
Lemma aer_fit_mesh_constant n z :
  (0 < n)%N -> avg n (fun _ => z) = z.
Proof.
move=> np.
by rewrite /avg sumr_const card_ffun !card_ord -[z *+ _]mulr_natr natrX mulfK ?aer_fit_mesh_size.
Qed.

(** Source for [aer_fit_mesh_refine]: blueprint eq:ce:inverse.
    Assign the same value to all refined subcubes of one subcube.
    This leaves the average unchanged. *)
Lemma aer_fit_mesh_refine n p f :
  (0 < p)%N ->
  (\sum_(z : F0 n * F0 p) f (node z.1))/mass (n* p)%N = avg n f.
Proof.
move=> pp0.
have pair : (\sum_(z : F0 n * F0 p) f (node z.1)) =
    \sum_(i : F0 n) \sum_(j : F0 p) f (node i).
  symmetry; exact (@pair_bigA C 0 +%R [the finType of F0 n] [the finType of F0 p]
    (fun (i : F0 n) (_ : F0 p) => f (node i))).
rewrite pair.
under eq_bigr do rewrite sumr_const card_ffun !card_ord -[_ *+ (p^m)%N]mulr_natr natrX.
rewrite -mulr_suml natrM exprMn invfM [(mass n)^-1*(mass p)^-1]mulrC mulrA.
by rewrite mulfK ?aer_fit_mesh_size.
Qed.

(** Source for [aer_fit_mesh_error]: blueprint eq:ce:inverse.
    The error of refinement is controlled by the modulus of continuity
    at the radius of one subcube. *)
Lemma aer_fit_mesh_error n p f M :
  (0 < n)%N -> (0 < p)%N ->
  (forall x y, cube x -> cube y ->
    (forall h, `|x h-y h| <= pi/n%:R) -> N (f x-f y) <= M) ->
  N (avg (n* p)%N f-avg n f) <= M.
Proof.
move=> np pp0 cmp.
rewrite -(aer_fit_mesh_refine n f pp0) /avg
  (reindex _ (onW_bij _ (@aer_fit_refine_bijective m n p pp0))) -mulrBl -sumrB.
pose u (z : F0 n * F0 p) := f (node (refine z))-f (node z.1).
have le : N (\sum_z u z) <= \sum_(z : F0 n * F0 p) M.
  apply: le_trans (real_seminorm_sum gn.1 u) _; apply: ler_sum=> [[i j]] _.
  exact (cmp _ _ (@aer_fit_node_inside R m _ _) (@aer_fit_node_inside R m _ _)
    (@aer_fit_refine_node R m n p i j)).
have pos : 0 < vol (n* p)%N by rewrite exprn_gt0 ?ltr0n ?muln_gt0 ?np ?pp0.
have same : mass (n* p)%N = emb (vol (n* p)%N) by rewrite rmorphXn rmorph_nat.
rewrite sumr_const card_prod !card_ffun !card_ord -expnMn -[M *+ _]mulr_natr natrX in le.
have size : N (mass (n* p)%N) = vol (n* p)%N by rewrite same complex_modulus_real (ger0_norm (ltW pos)).
rewrite -(ler_pM2r pos) -{1}size -complex_modulus_mul divfK //.
have good : (0 < n* p)%N by rewrite muln_gt0 np pp0.
exact (aer_fit_mesh_size good).
Qed.
End FitMesh.
