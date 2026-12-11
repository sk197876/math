(** Federer (1969), 4.2.26, pp. 430 and 432. Orthogonal
    coordinates of a balanced current on an affine plane
    give a balanced current in the plane's own dimension. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  InnerMetric HilbertFormCompactness CurrentSpaces FlatCurrentsUP
  IntegralCurrentClassesUP RectifiableCurrentBasic RectifiableCurrentPushforward
  CurrentLipschitzCompactImage CurrentFlatLipschitzPushforwardSealed
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  LipschitzUP MeasureAlmostBasic MeasureRestriction FatouNullRestriction
  HausdorffIsometricEmbedding NormalTopCoefficient NuRepresentativeDefinition
  NuRepresentativePlaneProjection.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuSubmanifoldPlaneRepresentative.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m nu : nat.
Local Notation X d := (R_n R d).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation XT d := (real_norm_metric_space (hN d)).
Local Notation IT d := (inner_metric_space (@euclidean_inner_productP R d)).
Local Notation Full d := (@setT (X d)).
Variable hU : forall x, Full n x -> norm_domain_interior (N n) (Full n) x.
Variable hV : forall y, Full m y -> norm_domain_interior (N m) (Full m) y.
Local Notation CT := (@current_space R h2 n (Full n) hU m).
Local Notation Flat := (@is_flat_current R h2 n m (Full n) hU).
Variables (f : X m -> X n) (g : X n -> X m).
Hypothesis hg : @is_locally_metric_lipschitz R (XT n) (XT m) (Full n) g.
Local Notation img := (fun (x : X n) (_ : True) => (Logic.I : Full m (g x))).
Local Notation Push := (@CurrentFlatLipschitzPushforward.value R h2 n m m
  (Full n) (Full m) hU hV g img hg).

(** Source for [nu_submanifold_plane_representative]: isolate
    the balanced orthogonal projection proved on p. 430 for
    use in the chart argument on p. 432. *)
Lemma nu_submanifold_plane_representative (T : CT) (hTF : Flat T) :
  @nu_representative R h2 n (Full n) hU nu m T ->
  @current_support R h2 n (Full n) hU m T `<=` f @` Full m ->
  cancel f g -> (forall x y, N n (f x - f y) = N m (x - y)) ->
  @is_metric_lipschitz_bound R (XT n) (XT m) (Full n) g 1 ->
  @nu_representative R h2 m (Full m) hV nu m (Push T hTF).
Proof.
have eU : hU = @normal_top_base_interior R n := Prop_irrelevance _ _.
have eV : hV = @normal_top_base_interior R m := Prop_irrelevance _ _.
subst hU; subst hV.
move=> hRep hSup hgf hIso hLip.
pose hUn := @normal_top_base_interior R n.
pose hVm := @normal_top_base_interior R m.
pose A := f @` Full m.
pose P := @CurrentFlatLipschitzPushforward.value R h2 n m m
  (Full n) (Full m) hUn hVm g img hg T hTF.
have [K hK] := hRep.1.
have hFin := rectifiable_current_finite_mass hK.
split.
- exists (@current_lipschitz_compact_image R n m (Full n) (Full m)
    hUn g img hg K).
  exact: rectifiable_current_lipschitz_pushforward hK.
have [hP hBound] := @nu_nonexpanding_pushforward_variation R h2 n m m
  g hg T hTF hFin hLip.
exists hP=> B.
have [hS _] := hRep.2.
pose G := @CurrentOpenAmbientVariation.value R h2 n m (Full n) hUn T hS.
have hm := @current_open_ambient_variation_measure R h2 n m (Full n) hUn T hS.
have hNull : G (~` A) = 0%E.
  apply: (measure_null_subset hm _
    (@current_open_ambient_variation_carried R h2 n m (Full n) hUn T hS)).
  by move=> x hx hs; exact: hx (hSup x hs).
have eSet : (g @^-1` B) `&` A = f @` B.
  apply/seteqP; split.
  - move=> x [hx [y _ hy]]; exists y; last exact hy.
    change (B (g x)) in hx.
    by rewrite -hy hgf in hx.
  - move=> x [y hy <-]; split.
    + by change (B (g (f y))); rewrite hgf.
    + by exists y.
have eG := @measure_conull_intersection_value R (XT n)
  G hm A (g @^-1` B) hNull.
have hDist (x y : IT m) : mdist (f x : IT n) (f y) = mdist x y.
  by rewrite !inner_metric_distanceE hIso.
have hH := @hausdorff_isometric_embedding_invariance R (IT m) (IT n)
  f g hgf hDist m B.
apply: (le_trans (hBound hS B)).
rewrite -/G -eG eSet -hH.
exact: (@nu_representative_bound R h2 n (Full n) hUn nu m T hRep hS _).
Qed.
End NuSubmanifoldPlaneRepresentative.
