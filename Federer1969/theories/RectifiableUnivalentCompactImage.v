(** Federer (1969), 4.1.28, p. 386, proof of (4) implies (3).
    The compact pieces of 3.2.18 have pairwise disjoint images.
    Place two compact parameter sets apart in R^m and extend their
    maps by 2.10.43. The extended map is one-to-one on their union. *)
From mathcomp Require Import all_boot all_order all_algebra functions
  classical_sets reals topology.
From Federer Require Import InnerNorm RealNormUP NormMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanAdditiveGroup
  LipschitzUP LipschitzBasic MetricLipschitzComposition MetricLipschitzCompactImage
  EuclideanCompactSourceSeparation CompactLipschitzAmbientGluing
  UnsignedSourceTranslation SmoothCompactSet.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CompactImages.
Variable R : realType.
Variables m n : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation MX := (real_norm_metric_space hNX).
Local Notation MY := (real_norm_metric_space hNY).

(** Source for [is_compact_univalent_lipschitz_image]: Federer 4.1.28,
    p. 386. A single globally Lipschitz map parametrises the given set
    injectively on a compact subset of its original source R^m. *)
Definition is_compact_univalent_lipschitz_image (E : set Y) : Prop :=
  exists C : set X, exists f : X -> Y,
    @compact MX C /\ @is_metric_lipschitz R MX MY setT f /\
    (forall x y, C x -> C y -> f x = f y -> x = y) /\ f @` C = E.

(** Source for [compact_univalent_lipschitz_image_union]: the gluing
    step in the choice of C and f in Federer 4.1.28, p. 386.
    The disjointness of the images preserves injectivity across the
    two translated parameter sets. *)
Lemma compact_univalent_lipschitz_image_union (E G : set Y) :
  (0 < m)%N -> (forall y, E y -> G y -> False) ->
  is_compact_univalent_lipschitz_image E ->
  is_compact_univalent_lipschitz_image G ->
  is_compact_univalent_lipschitz_image (E `|` G).
Proof.
move=> hm hDis [C [f [hC [hf [hfi hE]]]]] [D [g [hD [hg [hgi hG]]]]].
have [z hApart] := @positive_euclidean_compact_translate_disjoint R m hm C D hC hD.
pose t := @euclidean_translation R m z.
pose s := @euclidean_translation R m (-z).
have htD : @is_metric_lipschitz R MX MX D t.
  have [L [hL hBound]] := @unsigned_source_translation_lipschitz R m z.
  exists L; split; first exact: hL.
  exact: (@metric_lipschitz_bound_restrict R MX MX setT D t L
    (fun _ _ => Logic.I) hBound).
have hcD := @metric_lipschitz_compact_image R MX MX D t hD htD.
pose A := @Build_smooth_compact_set R X NX hNX setT C (fun _ _ => Logic.I) hC.
pose B := @Build_smooth_compact_set R X NX hNX setT (t @` D) (fun _ _ => Logic.I) hcD.
have hgs := @metric_lipschitz_whole_composite R MX MX MY s g
  (@unsigned_source_translation_lipschitz R m (-z)) hg.
have [F [hF [hFC hFB]]] := @compact_lipschitz_ambient_gluing_exists R m n
  A B f (fun x => g (s x)) hApart hf hgs.
have hFD x (hx : D x) : F (t x) = g x.
  have htx : (t @` D) (t x) by exists x.
  by rewrite (@hFB (t x) htx) /s /t euclidean_translationK.
have hCross x y (hx : C x) (hy : D y) : f x <> g y.
  move=> heq; apply: (@hDis (f x)).
  - rewrite -hE; by exists x.
  - rewrite heq -hG; by exists y.
exists (C `|` (t @` D)), F; split; first exact: compactU hC hcD.
split; first exact: hF.
split.
- move=> x y [hx|[u hu <-]] [hy|[v hv <-]].
  + rewrite (@hFC x hx) (@hFC y hy); exact: (@hfi x y hx hy).
  + rewrite (@hFC x hx) (@hFD v hv) => eqv; by case: (@hCross x v hx hv eqv).
  + rewrite (@hFD u hu) (@hFC y hy) => eqv; by case: (@hCross y u hy hu (esym eqv)).
  + rewrite (@hFD u hu) (@hFD v hv) => eqv.
    by rewrite (@hgi u v hu hv eqv).
- rewrite -hE -hG; apply/seteqP; split.
  + move=> y [x [hx|[v hv <-]] <-].
    * left; rewrite (@hFC x hx); by exists x.
    * right; rewrite (@hFD v hv); by exists v.
  + move=> y [[x hx <-]|[v hv <-]].
    * exists x; first by left.
      exact: (@hFC x hx).
    * exists (t v); first by right; exists v.
      exact: (@hFD v hv).
Qed.
End CompactImages.
