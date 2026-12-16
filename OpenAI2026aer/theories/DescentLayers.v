(** OpenAI (2026), Lemma 2.7. Integrate a distribution
    estimate at a geometric sequence of heights. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureIntegralUP MeasureAlmostUP
  MeasureAlmostBasic MeasureRestriction RegularMeasureUP MeasureCharacteristicIntegral
  SummableRealFunctionUP SummableRealArithmetic CharacteristicFunctionUP
  CharacteristicFunctionSealed RealTotalCharacteristicBounds.
From OpenAI2026aer Require Import WeightedImage HeightLower.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DescentLayers.
Variables (R : realType) (X : topologicalType) (mu : set X -> \bar R).
Hypotheses (mm : is_measure mu) (reg : is_regular_measure mu).
Local Notation int mu f b := (is_measure_integral mu (real_total_integrand f) b%:E).
Local Notation chi := (@CharacteristicFunction.value R X).
Local Notation laws := (@CharacteristicFunction.laws R X).

(** Source for [aer_layer_cover]: blueprint eq:lt:config-moment.
    Use a measurable hull of an arbitrary exceptional set. *)
Lemma aer_layer_cover (T : set X) (c a : R) :
  0 <= c -> (mu T <= a%:E)%E ->
  exists (g : X -> R) b, [ /\ int mu g b, b <= c*a,
    forall x, 0 <= g x & forall x, T x -> c <= g x ].
Proof.
move=> cn mass; have [D [sub [md eq]]] := reg T.
rewrite eq in mass.
have fin : mu D \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative mm _)).
  exact (le_lt_trans mass (ltry _)).
have le : fine (mu D) <= a by rewrite -lee_fin (fineK fin).
have di := aer_characteristic_integral mm md; rewrite -(fineK fin) in di.
exists (fun x => c * chi D x),(c * fine (mu D)); split.
- exact (real_total_integral_scale mm c di).
- exact (ler_wpM2l cn le).
- move=> x; case: (pselect (D x))=> dx.
  + by rewrite (characteristic_on_set (laws _) dx) mulr1.
  by rewrite (characteristic_off_set (laws _) dx) mulr0.
by move=> x tx; rewrite (characteristic_on_set (laws _) (sub x tx)) mulr1.
Qed.

Variables (T : set X) (f : X -> R) (W A M N : R).
Local Notation q := (A / 2).
Local Notation h n := (W*A^+n).
Local Notation cost := (W*A*N/(1-q)).
Local Notation rest n := (cost*q^+n).
Hypotheses (wn : 0 <= W) (an : 0 <= A) (small : A < 2) (nn : 0 <= N)
  (mass : (mu T <= M%:E)%E)
  (tail : forall n, (mu (T `&` [set x | (h n < f x)%R]) <= (N/2^+n)%:E)%E).

(** Source for [aer_layer_step]: blueprint eq:lt:config-moment.
    The mass above level n pays for the next height. *)
Lemma aer_layer_step n : h n.+1*(N/2^+n) + rest n.+1 = rest n.
Proof.
have pos : 0 < 1-q by rewrite subr_gt0 ltr_pdivrMr ?ltr0n // mul1r.
have eqn : cost - cost*q = W*A*N.
  have hi := divfK (lt0r_neq0 pos) (W*A*N).
  by rewrite mulrBr mulr1 in hi.
have price : h n.+1 * (N/2^+n) = W*A*N * q^+n.
  by rewrite exprS exprMn exprVn; ring.
rewrite price -{1}eqn exprS.
by rewrite mulrBl [cost * (q * _)]mulrA subrK.
Qed.

(** Source for [aer_layer_majorant]: blueprint eq:lt:config-moment.
    Retain the sum of the remaining geometric series in the
    induction estimate. *)
Lemma aer_layer_majorant n :
  exists (g : X -> R) a, [ /\ int mu g a, a + rest n <= W*M + cost,
    forall x, 0 <= g x & forall x, T x -> f x <= h n -> f x <= g x ].
Proof.
elim: n=> [|n [g [a [gi le gn gh]]]].
- have [g [a [gi le gn gh]]] := aer_layer_cover wn mass.
  exists g,a; rewrite !expr0 !mulr1; split=> //.
  + by rewrite lerD2r.
  exact (fun x tx fx => le_trans fx (gh x tx)).
have hn : 0 <= h n.+1 := mulr_ge0 wn (exprn_ge0 _ an).
have [k [b [ki kb kn kh]]] := aer_layer_cover hn (tail n).
exists (fun x => g x+k x),(a+b); split.
- exact (real_total_integral_add mm gi ki).
- rewrite -addrA; apply: (le_trans _ le); rewrite lerD2l.
  by apply: (le_trans (lerD kb (lexx _))); rewrite aer_layer_step.
- exact (fun x => addr_ge0 (gn x) (kn x)).
move=> x tx fx; case: (leP (f x) (h n))=> prev.
- exact (ler_wpDr (kn x) (gh x tx prev)).
exact (ler_wpDl (gn x) (le_trans fx (kh _ (conj tx prev)))).
Qed.

(** Source for [aer_layer_integral]: blueprint eq:lt:config-moment.
    A bound by any finite level suffices. *)
Theorem aer_layer_integral (a : R) :
  measure_measurable mu T -> int (measure_restrict mu T) f a ->
  (exists n, forall x, T x -> f x <= h n) -> a <= W*M + cost.
Proof.
move=> mt fi [n high].
have [g [b [gi le gn gh]]] := aer_layer_majorant n.
have pos : 0 < 1-q by rewrite subr_gt0 ltr_pdivrMr ?ltr0n // mul1r.
have cn := divr_ge0 (mulr_ge0 (mulr_ge0 wn an) nn) (ltW pos).
have rn := mulr_ge0 cn (exprn_ge0 n (divr_ge0 an (ler0n R 2))).
apply: (le_trans _ (le_trans (ler_wpDr rn (lexx b)) le)).
exact (aer_restricted_minorant mm mt fi gi (fun x tx => gh x tx (high x tx))
  (fun x _ => gn x)).
Qed.
End DescentLayers.
