(** Federer (1969), 4.3.10, p. 448, and 4.3.11, p. 448:
    the almost-everywhere estimates for fixed displacements hold
    simultaneously on the pairs of a translate of a countable dense
    set. The translation law is 2.7.16, p. 135. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLebesgueDimensions EuclideanLebesgueTranslation
  EuclideanBallVolume EuclideanClosedBallVolume MetricClosedBalls
  FiniteCoordinates FiniteNormMetricPolish FiniteNormCompactHull
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceIntegralHolderDense.
Variable R : realType.
Variable n : nat.
Local Notation Y := (R_n R n).
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation YM := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).

(** Source for [slice_integral_holder_translate_almost]: translations
    preserve conull sets by 2.7.16, p. 135, as used for the
    displacement of the slices in 4.3.10, p. 447. *)
Lemma slice_integral_holder_translate_almost (P : set YT) (a : Y) :
  measure_almost_everywhere Leb P ->
  measure_almost_everywhere Leb [set x | P (x+a)].
Proof.
rewrite /measure_almost_everywhere=> hP.
have hSet : ~` [set x : YT | P (x+a)] = [set -a+y | y in ~` P].
  apply/seteqP; split=> [x hx|_ [y hy <-]].
  - by exists (x+a)=> //; rewrite [x+a]addrC addKr.
  by rewrite /= addrAC addNr add0r.
by rewrite hSet euclidean_lebesgue_translation hP.
Qed.

(** Source for [slice_integral_holder_dense_pairs]: the dense-set
    extension in 4.3.10, p. 448, for integral flat distances as in
    4.3.11, p. 448. Countability uses the finite Euclidean topology
    in 3.1.1, p. 211. *)
Theorem slice_integral_holder_dense_pairs (P : set YT) (Q : YT -> YT -> Prop) :
  measure_almost_everywhere Leb P ->
  (forall d : Y, measure_almost_everywhere Leb [set y | Q y (y+d)]) ->
  exists D : set YT, dense D /\ (forall x, D x -> P x) /\
    (forall x y, D x -> D y -> Q x y).
Proof.
move=> hP hQ.
have [D [hCount hDense]] := @finite_norm_metric_separable R Y NY hNY n
  (@coordinate_basis R n) (@coordinate_basisP R n).
pose G u := [set x : YT | P (x+u) /\ forall v, D v -> Q (x+u) (x+v)].
have hPair (u v : YT) : measure_almost_everywhere Leb [set x : YT | Q (x+u) (x+v)].
  have h := slice_integral_holder_translate_almost u (hQ (v-u)).
  apply: (measure_almost_everywhere_mono hLeb _ h)=> x hx.
  have hShift : (x+u)+(v-u) = x+v by rewrite -addrA [u+(v-u)]addrC subrK.
  by move: hx; rewrite /= hShift.
have hG u : measure_almost_everywhere Leb (G u).
  have h1 := slice_integral_holder_translate_almost u hP.
  have h2 := measure_almost_everywhere_countable hLeb hCount
    (fun v _ => hPair u v).
  apply: (measure_almost_everywhere_mono hLeb _
    (measure_almost_everywhere_and hLeb h1 h2))=> x [hx hAx].
  by split=> // v hv; exact: hAx v hv.
have hAll := measure_almost_everywhere_countable hLeb hCount
  (fun u _ => hG u).
have hNonzero : Leb setT <> 0%E.
  move=> hZero.
  have h := measure_mono hLeb (subsetT (metric_closed_ball (0:YM) 1)).
  rewrite hZero (@euclidean_closed_ball_normalized_volume R n 0 1 ler01)
    expr1n mulr1 lee_fin in h.
  by move: (euclidean_unit_ball_volumeE R n).2; rewrite ltNge h.
have [x0 hx0] : exists x, forall u, D u -> G u x.
  apply: contrapT=> hNone; apply: hNonzero.
  have hSet : (~` (\bigcap_(u in D) G u)) = setT.
    apply/seteqP; split=> x _; first exact: Logic.I.
    by move=> hx; apply: hNone; exists x.
  by rewrite /measure_almost_everywhere hSet in hAll.
pose shift (u : YT) : YT := u+x0.
exists (shift @` D); split.
- move=> O [y hy] hO.
  have hCont : continuous shift := @norm_translation_continuous R Y NY hNY x0.
  have hOpen : open (shift @^-1` O) := (@continuousP YT YT shift).1 hCont _ hO.
  have hHit : (shift @^-1` O) (y-x0) by rewrite /= /shift subrK.
  have [u [hu huO]] := hDense _ (ex_intro _ _ hHit) hOpen.
  have hImage : (shift @` D) (shift u) by exists u.
  exists (shift u); split=> //.
split.
- move=> x [u hu <-].
  by rewrite /shift addrC; exact: (hx0 u hu).1.
- move=> x y [u hu <-] [v hv <-].
  by rewrite /shift [u+x0]addrC [v+x0]addrC; exact: ((hx0 u hu).2 v hv).
Qed.
End SliceIntegralHolderDense.
