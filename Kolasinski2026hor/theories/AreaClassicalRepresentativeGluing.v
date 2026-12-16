(** MK2, Lemma 7.6. Glue the class-one representatives on the
    strict interior balls to represent the original solution on the open ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions Hom InnerNorm InnerMetric HilbertFormCompactness RealNormUP
  NormClassOneUP NormClassOneRestriction NormRegularity NormRegularityLocal
  CurrentDomain CurrentMapDifferential CurrentClassOneMapDifferential DifferenceQuotientBasics
  EuclideanContinuousAlmostEquality EuclideanOpenDomainMeasure OpenSubspaceMeasure
  EllipticInwardBalls MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureRestriction RestrictedApproximateTangent
  AdmissibleDeformationRectifiableRestriction.
From GT2001 Require Import SobolevTraceGradientApproximation PotentialMorreyMollification.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AreaClassicalRepresentativeGluing.
Variables (R : realType) (m k : nat) (a : inner_metric_space (@euclidean_inner_productP R m)).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation T := (inner_metric_space hX).
Local Notation B r := [set x : T | NX (x-a) < r].
Local Notation hB r := (@gt_ball_norm_domain_interior R m a r).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation hM r := (@gt_ball_lebesgue_measurable R m a r).
Local Notation mu r := (measure_restrict Leb (B r)).
Local Notation hm r := (measure_restrict_is_measure hLeb (B r)).
Local Notation D := (@current_map_differential R m k).

Lemma mk2_7_6_continuous_representatives_agree_on_ball r (f g : X -> Y) :
  norm_class_zero NX NY (B r) f -> norm_class_zero NX NY (B r) g ->
  measure_almost_everywhere (mu r) [set x : T | f x=g x] ->
  forall x, B r x -> f x=g x.
Proof.
move=> hf hg hAE.
apply: (@euclidean_continuous_almost_equal R m Y NY GY (B r) f g hf hg).
rewrite /measure_almost_everywhere /euclidean_open_domain_measure /open_subspace_measure.
change (Leb (B r `&` (~` [set x : T | f x=g x])) = 0%E) in hAE.
apply: (@measure_null_subset R T Leb hLeb _ _ _ hAE).
move=> x [y hy <-]; split; first exact: set_valP y.
exact hy.
Qed.

Theorem mk2_7_6_glue_class_one_representatives r (u : X -> Y) (F : X -> H) :
  0 < r ->
  (forall s, 0 < s -> s < r ->
    exists (v : X -> Y) (Dv : X -> H),
      is_norm_class_one_field NX NY (B s) v Dv /\
      measure_almost_everywhere (mu s) [set x : T | v x=u x] /\
      measure_almost_everywhere (mu s) [set x : T | Dv x=F x]) ->
  exists v : X -> Y,
    norm_class GX GY (B r) v 1%N /\
    measure_almost_everywhere (mu r) [set x : T | v x=u x] /\
    measure_almost_everywhere (mu r) [set x : T | D (B r) v x=F x].
Proof.
move=> hr hLocal.
have hr2 : 0 < r/2 by rewrite divr_gt0 ?ltr0n.
have [d [hd [hMono hSmall]]] := @elliptic_positive_radii_decrease R (r/2) hr2.
pose s i := r-d i.
have hs0 i : 0 < s i.
  have [_ hi] := andP (hd i).
  rewrite /s.
  lra.
have hs1 i : s i < r by rewrite /s ltrBlDr ltrDl; exact: (andP (hd i)).1.
have hSub b c : b <= c -> B b `<=` B c by move=> h x hx; exact: lt_le_trans hx h.
have hCover x : B r x -> exists i, B (s i) x.
  move=> hx.
  have hGap : 0 < r-NX (x-a) by rewrite subr_gt0.
  have [i hi] := hSmall _ hGap.
  exists i.
  have hd0 := hi i (leqnn i).
  change (NX (x-a) < s i).
  rewrite /s; lra.
have hChoice i : exists q : (X -> Y)*(X -> H),
    is_norm_class_one_field NX NY (B (s i)) q.1 q.2 /\
    measure_almost_everywhere (mu (s i)) [set x : T | q.1 x=u x] /\
    measure_almost_everywhere (mu (s i)) [set x : T | q.2 x=F x].
  have [v [w hw]] := hLocal (s i) (hs0 i) (hs1 i).
  by exists (v,w).
have [q hQ] := choice hChoice.
pose v i := (q i).1.
pose w i := (q i).2.
have hRest b c (P : set T) : b <= c -> measure_almost_everywhere (mu c) P ->
    measure_almost_everywhere (mu b) P.
  move=> h hP.
  have e : measure_restrict (mu c) (B b)=mu b.
    rewrite measure_restrict_intersection.
    congr (measure_restrict Leb _); apply/seteqP; split=> x hx.
    - exact hx.2.
    exact (conj (hSub b c h x hx) hx).
  rewrite -e; exact: (@measure_restrict_almost_everywhere R T (mu c) (hm c) (B b) P hP).
have hEq i j x : B (s i) x -> B (s j) x -> v i x=v j x.
  move=> hi hj.
  pose b := Num.min (s i) (s j).
  have hb x0 : B b x0 -> B (s i) x0 /\ B (s j) x0.
    change ((NX (x0-a) < b) -> (NX (x0-a) < s i) /\ (NX (x0-a) < s j)).
    by rewrite /b lt_min=> /andP [].
  apply: (@mk2_7_6_continuous_representatives_agree_on_ball b (v i) (v j) _ _ _ x).
  - exact: (norm_class_one_zero (norm_class_one_field_open_restriction
      (fun z hz => (hb z hz).1) (hB b) (hQ i).1)).
  - exact: (norm_class_one_zero (norm_class_one_field_open_restriction
      (fun z hz => (hb z hz).2) (hB b) (hQ j).1)).
  - have hI := hRest b (s i) _ ltac:(by rewrite /b ge_min lexx) (hQ i).2.1.
    have hJ := hRest b (s j) _ ltac:(by rewrite /b ge_min lexx orbT) (hQ j).2.1.
    apply: (@measure_almost_everywhere_mono R T (mu b) (hm b) _ _ _
      (@measure_almost_everywhere_and R T (mu b) (hm b) _ _ hI hJ))=> z [h1 h2].
    exact: etrans h1 (esym h2).
  change (NX (x-a) < b).
  have hi' : NX (x-a) < s i := hi.
  have hj' : NX (x-a) < s j := hj.
  by rewrite /b lt_min hi' hj'.
pose idx x := if pselect (exists i, B (s i) x) is left h then sval (cid h) else 0%N.
pose f x := v (idx x) x.
have hIdx x : B r x -> B (s (idx x)) x.
  move=> hx; rewrite /idx; case: pselect=> [h|h].
  - exact: svalP (cid h).
  by exfalso; apply: h; exact: hCover.
have hInc i := hSub _ _ (ltW (hs1 i)).
have hAgree i x : B (s i) x -> v i x=f x.
  move=> hx; exact (hEq i (idx x) x hx (hIdx x (hInc i x hx))).
have hClass i : norm_class GX GY (B (s i)) (v i) 1%N.
  apply/(norm_class_firstP GX GY); exists (w i); exact (hQ i).1.
have hf : norm_class GX GY (B r) f 1%N.
  apply: norm_class_local_representatives=> x /hCover [i hi].
  exists (B (s i)), (v i); split; first exact hi.
  split; first exact (hInc i).
  split; first exact (hClass i).
  exact (hAgree i).
have hGrad i x : B (s i) x -> D (B r) f x=w i x.
  move=> hx.
  rewrite -(@current_map_differential_open_subset R m k (B r) (B (s i)) f x hf (hInc i) (hB (s i) hx)).
  rewrite -(@current_map_differential_domain_agreement R m k (B (s i)) (v i) f (hAgree i) (hClass i) x hx).
  exact: (@current_map_differential_unique R m k (B (s i)) (v i) x (w i x)
    (norm_class_one_differential (hQ i).1 hx)).
have hGlue (P : set T) : (forall i, measure_almost_everywhere (mu (s i)) P) ->
    measure_almost_everywhere (mu r) P.
  move=> hP.
  have hImp i : measure_almost_everywhere (mu r) [set x : T | B (s i) x -> P x].
    rewrite /measure_almost_everywhere /measure_restrict.
    have hNull : Leb (B (s i) `&` (~` P))=0%E := hP i.
    apply: (@measure_null_subset R T Leb hLeb _ _ _ hNull)=> x [_ hx].
    split.
    - case: (pselect (B (s i) x))=> // hNot.
      by exfalso; apply: hx=> hi; exfalso; exact: hNot hi.
    by move=> hp; apply: hx=> _.
  have hCount : countable (@setT nat) := countableP _.
  have hAll := @measure_almost_everywhere_countable R T [the choiceType of (nat : Type)] (mu r) (hm r)
    setT _ hCount (fun i _ => hImp i).
  have hOn := @measure_restrict_almost_everywhere_set R T Leb hLeb (B r).
  apply: (@measure_almost_everywhere_mono R T (mu r) (hm r) _ _ _
    (@measure_almost_everywhere_and R T (mu r) (hm r) _ _ hAll hOn))=> x [hA hx].
  have [i hi] := hCover x hx.
  exact: hA i Logic.I hi.
exists f; split; first exact hf.
split; apply: hGlue=> i.
- have hOn := @measure_restrict_almost_everywhere_set R T Leb hLeb (B (s i)).
  apply: (@measure_almost_everywhere_mono R T (mu (s i)) (hm (s i)) _ _ _
    (@measure_almost_everywhere_and R T (mu (s i)) (hm (s i)) _ _ (hQ i).2.1 hOn))=> x [h hx].
  exact (etrans (esym (hAgree i x hx)) h).
have hOn := @measure_restrict_almost_everywhere_set R T Leb hLeb (B (s i)).
apply: (@measure_almost_everywhere_mono R T (mu (s i)) (hm (s i)) _ _ _
  (@measure_almost_everywhere_and R T (mu (s i)) (hm (s i)) _ _ (hQ i).2.2 hOn))=> x [h hx].
exact (etrans (hGrad i x hx) h).
Qed.
End AreaClassicalRepresentativeGluing.
