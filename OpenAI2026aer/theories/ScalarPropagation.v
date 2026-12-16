(** OpenAI (2026), Lemma 2.5. Compare the selected counts
    on a chain of intermediate balls in the reference surface. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric RealNormUP NormMetric HilbertFormCompactness
  NormCoordinateSystemUP HausdorffMeasure MeasureUP MeasureBasic
  MeasurePushforward MeasureRestriction MeasureScaleIntegral MeasureSplit.
From OpenAI2026aer Require Import CompactCoordinates.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ScalarPropagation.
Variables (R : realType) (m n : nat).
Local Notation E := (R_n R m).
Local Notation V := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation GN := (inner_norm_real_norm hA).
Local Notation GV := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hA).
Local Notation Y := (inner_metric_space hB).
Variables (S W : set Y) (A : set X) (phi : V -> E) (psi : E -> V).
Hypothesis chart : is_norm_coordinate_system GV GN S W A phi psi 2%N.
Variable P : set X.
Hypothesis pa : P `<=` A.
Local Notation D := (psi @` P).

Local Notation Ha := (@hausdorff_measure R Y m).
Local Notation mu := (measure_pushforward (phi : Y -> X) (measure_restrict Ha D)).
Variable count : V -> \bar R.

(** Source for [aer_scalar_physical_level]: blueprint lt:scalar.
    A condition on the count in coordinates determines the
    corresponding subset of the reference surface. *)
Lemma aer_scalar_physical_level (G : set X) (P0 : \bar R -> Prop) :
  G `<=` P ->
  mu (G `&` [set x | P0 (count (psi x))]) =
    Ha ((psi @` G) `&` [set y | P0 (count y)]).
Proof.
move=> gp; rewrite (aer_compact_coordinate_mass chart pa).
congr (Ha _); apply/seteqP; split.
- move=> y [x [_ [gx good]] <-].
  by split=> //; exists x.
move=> y [[x gx <-] good].
by exists x=> //; split; [exact (gp x gx)|split].
Qed.

(** Source for [aer_scalar_physical_error]: blueprint eq:lt:scalar-mass.
    Undo the volume normalisation before comparing two
    intermediate balls of different radii. *)
Lemma aer_scalar_physical_error (G : set X) (q : nat) (s b : R) :
  G `<=` P -> 0 < s ->
  (measure_scale (s^+m)^-1 mu (G `&` [set x | count (psi x) <> (q%:R)%:E]) <= b%:E)%E ->
  (Ha ((psi @` G) `&` [set y | count y <> (q%:R)%:E]) <= (s^+m*b)%:E)%E.
Proof.
move=> gp sp.
rewrite /measure_scale (aer_scalar_physical_level (fun t => t <> (q%:R)%:E) gp)=> hi.
have rp := exprn_gt0 m sp.
have rn : (0 <= (s^+m)%:E)%E by rewrite lee_fin ltW.
have bd := lee_wpmul2l rn hi.
by rewrite muleA -!EFinM (mulfV (lt0r_neq0 rp)) mul1e in bd.
Qed.

Local Notation err G q := (G `&` [set y | count y <> (q%:R)%:E]).

(** Source for [aer_scalar_overlap]: blueprint lt:scalar.
    Compare the two exceptional volumes in the same measure.
    Neither exceptional set has to be measurable. *)
Lemma aer_scalar_overlap (G J0 : set Y) (r q : nat) :
  (Ha (err G r) + Ha (err J0 q) < Ha (G `&` J0))%E -> r = q.
Proof.
move=> more; apply: contrapT=> ne.
have cover : G `&` J0 `<=` err G r `|` err J0 q.
  move=> y [gy jy]; case: (pselect (count y = (r%:R)%:E))=> eq.
  - right; split=> // same.
    apply: ne; apply/eqP; rewrite -(@eqr_nat R); apply/eqP.
    exact (EFin_inj (eq_trans (esym eq) same)).
  by left; split.
have mh := @hausdorff_measure_is_measure R Y m.
by move: more; rewrite ltNge (@measure_binary_cover R Y Ha mh _ _ _ cover).
Qed.

(** Source for [aer_lemma_2_5_chain]: blueprint lt:scalar and
    rem:lt-scalar-radii. The balls may be images under
    different charts of the same reference surface. *)
Theorem aer_lemma_2_5_chain (G : nat -> set Y) (q : nat -> nat) (k : nat) :
  (forall j, (j < k)%N ->
    (Ha (err (G j) (q j)) + Ha (err (G j.+1) (q j.+1)) < Ha (G j `&` G j.+1))%E) ->
  q 0%N = q k.
Proof.
elim: k=> // k ih adj.
have prev := ih (fun j lt => adj j (ltn_trans lt (ltnSn k))).
by rewrite prev; exact (aer_scalar_overlap (adj k (ltnSn k))).
Qed.
End ScalarPropagation.
