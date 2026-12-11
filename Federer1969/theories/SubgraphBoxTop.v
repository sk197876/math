(** Federer (1969), 4.5.9, proof of (1), p. 486: "E^n x delta_0 =
    p^*_# E^n", localised to the cube (-r, r)^n: the product of E^n
    restricted (-r, r)^n with delta_0, moved from R^n x R^1 to
    R^(n+1), is the flat image (4.1.14, p. 371) of E^n restricted
    (-r, r)^n under p^*(x) = (x, 0) (4.1.8, p. 362; 4.1.11, p. 365).
    Supporting results (supplied proof detail). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading CurrentSpaces
  CurrentDegreeTransport EuclideanCharacteristicCurrent
  OpenEuclideanCharacteristicCurrent CurrentOpenRestriction
  CurrentOpenRestrictionIdentity CurrentDomainTransport EuclideanCartesianMap
  EuclideanCartesianSwap EuclideanCartesianSwapLinear CurrentCartesianDomain
  CurrentCartesianProductSealed CurrentCartesianPointInclusion
  CurrentCompactRightPointProduct CurrentDirac EuclideanOneCoordinate
  LipschitzUP LipschitzBasic FlatCurrentsUP CurrentLipschitzCompactImage
  CurrentBoundedCharacteristicFlat CurrentFlatLipschitzPushforwardSealed
  CurrentCompactLipschitzPushforwardSealed
  CurrentCompactLipschitzPushforwardSmooth
  CurrentLipschitzPushforwardExtensional
  CoveringFamilyUP CoveringFamilyLaws MetricBoundedClosureLaws MetricClosedBalls
  EuclideanLebesgueDimensions MeasureUP EuclideanBlockCoordinates
  SubgraphGraphMap SubgraphShearLipschitz SubgraphBoxAction SubgraphBoxProduct
  SubgraphBoxProductBoundary.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [subgraph_target_transport]: moving the target of a flat
    image f_# T (4.1.14, p. 371) to an equal open set, as used in
    Federer 4.5.9, proof of (1), p. 486.  Supporting lemma. *)
Lemma subgraph_target_transport (R : realType) (h2 : (1 + 1 : R) != 0)
    N nu k (U : set (R_n R N)) (V V' : set (R_n R nu))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R N)) U x)
    (hV : forall y, V y -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R nu)) V y)
    (hV' : forall y, V' y -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R nu)) V' y)
    (e : V = V') (f : R_n R N -> R_n R nu) (hI : forall x, U x -> V (f x))
    (hI' : forall x, U x -> V' (f x)) hL hL'
    (T : @current_space R h2 N U hU k) hT :
  @current_domain_transport R h2 nu V hV V' e hV' k
    (@CurrentFlatLipschitzPushforward.value R h2 N nu k U V hU hV f hI hL
      T hT) =
  @CurrentFlatLipschitzPushforward.value R h2 N nu k U V' hU hV' f hI' hL'
    T hT.
Proof.
subst V'; have -> : hV' = hV by exact: Prop_irrelevance.
rewrite current_domain_transport_refl.
by rewrite (Prop_irrelevance hI' hI) (Prop_irrelevance hL' hL).
Qed.

Section SubgraphGraphLipschitz.
Variable R : realType.
Variable n : nat.
Local Notation EZ := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation EX := (inner_metric_space (@euclidean_inner_productP R (n + 1))).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Variable f : R_n R n -> R.
Variable L : R.
Hypothesis hL : 0 <= L.
Hypothesis hf : forall y z, `|f y - f z| <= L * NZ (y - z).

(** Source for [subgraph_graph_metric_lipschitz]: g is Lipschitzian
    when f is, Federer 4.5.9 (1), p. 482 (2.2.7, p. 64).  Supporting
    lemma. *)
Lemma subgraph_graph_metric_lipschitz :
  @is_metric_lipschitz R EZ EX setT (subgraph_graph_map f).
Proof.
exists (1 + L); split; first by rewrite ltr_wpDr.
split; first by rewrite addr_ge0.
move=> y z _ _; rewrite !inner_metric_distanceE.
exact: subgraph_graph_lipschitz_bound hf y z.
Qed.
End SubgraphGraphLipschitz.

Section SubgraphBoxTop.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation W := (R_n R 1).
Local Notation X := (R_n R (n + 1)).
Local Notation EZ := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NW := (inner_norm (@euclidean_inner_productP R 1)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hFullZ :=
  (fun (x : Z) (_ : True) => norm_full_domain_interior NZ x).
Local Notation hFullW :=
  (fun (x : W) (_ : True) => norm_full_domain_interior NW x).
Local Notation hFullX :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation AB := (@euclidean_cartesian_set R n 1 setT setT).
Local Notation hAB := (@current_cartesian_domain_open R n 1 (fun _ => True)
  (fun _ => True) hFullZ hFullW).
Local Notation embed := (@euclidean_one_embed R).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation Qo := (@subgraph_open_cube R n r).
Local Notation hQo := (@subgraph_open_cube_measurable R n r hr).
Local Notation S := (@open_euclidean_characteristic_current R h2 n setT
  hFullZ Qo hQo).
Local Notation iota := (@subgraph_graph_map R n (fun _ => 0)).

(** Source for [subgraph_open_cube_bounded]: (-r, r)^n is bounded,
    Federer 4.5.9, proof of (1), p. 486.  Supporting lemma. *)
Lemma subgraph_open_cube_bounded : @metric_set_bounded R EZ Qo.
Proof.
have hr0 : 0 <= r := ltW hr.
apply: (@metric_bounded_subset R EZ Qo
  (metric_closed_ball (0 : EZ) ((n%:R + 1) * r))); last first.
  by apply: covering_closed_ball_bounded; rewrite mulr_ge0 // addr_ge0.
move=> y hy; rewrite /metric_closed_ball /= inner_metric_distanceE sub0r.
rewrite inner_normN; apply: subgraph_coordinate_norm_bound => // k.
by have := hy k; rewrite ler_norml => /andP [/ltW -> /ltW ->].
Qed.

(** Source for [subgraph_open_cube_flat]: E^n restricted (-r, r)^n is
    flat (4.1.24, p. 382), Federer 4.5.9, proof of (1), p. 486.
    Supporting lemma. *)
Lemma subgraph_open_cube_flat :
  @is_flat_current R h2 n n (fun _ => True) hFullZ S.
Proof.
rewrite /open_euclidean_characteristic_current.
rewrite current_open_restriction_identity.
exact: current_bounded_characteristic_flat subgraph_open_cube_bounded.
Qed.

(** Source for [subgraph_zero_lipschitz]: p^*(x) = (x, 0) is
    Lipschitzian, Federer 4.5.9, proof of (1), p. 486.  Supporting
    lemma. *)
Lemma subgraph_zero_lipschitz :
  @is_locally_metric_lipschitz R (real_norm_metric_space hNZ)
    (real_norm_metric_space hNX) setT iota.
Proof.
apply: metric_lipschitz_is_local.
apply: (@subgraph_graph_metric_lipschitz R n (fun _ => 0) 0 (lexx 0)).
by move=> y z; rewrite subrr normr0 mul0r.
Qed.

(** Source for [subgraph_right_inclusion_zero]: the inclusion x |-> (x,
    0) of 4.1.11, p. 365, is p^* = g for f = 0, Federer 4.5.9, proof of
    (1), p. 486.  Supporting lemma. *)
Lemma subgraph_right_inclusion_zero (x : Z) :
  @current_cartesian_right_point_inclusion R n 1 (embed 0) x = iota x.
Proof.
rewrite /current_cartesian_right_point_inclusion /=.
by rewrite /euclidean_cartesian_swap /current_cartesian_point_inclusion
  euclidean_block_joinK.
Qed.

Local Notation PushI := (@CurrentFlatLipschitzPushforward.value R h2 n
  (n + 1) n (fun _ => True) (fun _ => True) hFullZ hFullX iota
  (fun _ _ => Logic.I) subgraph_zero_lipschitz).

(** Source for [subgraph_box_top_pushforward]: (E^n restricted (-r,
    r)^n) x delta_0 = p^*_#(E^n restricted (-r, r)^n), Federer 4.5.9,
    proof of (1), p. 486 ("E^n x delta_0 = p^*_# E^n"), localised
    (4.1.8, p. 362; 4.1.11, p. 365; 4.1.14, p. 371).  Supporting lemma
    (supplied proof detail). *)
Lemma subgraph_box_top_pushforward :
  @current_domain_transport R h2 (n + 1) AB hAB (fun _ => True)
    (@subgraph_box_product_domain R n) hFullX n
    (@subgraph_box_top R h2 n r hr) = PushI S subgraph_open_cube_flat.
Proof.
have [K hK] := subgraph_open_cube_flat.
pose hT := @flat_supported_current_compact R h2 n n (fun _ => True) hFullZ
  K S hK.
rewrite /subgraph_box_top.
rewrite (@current_compact_right_point_product R h2 n 1 n setT setT hFullZ
  hFullW (embed 0) Logic.I S hT).
have hIncl : @current_cartesian_right_point_inclusion R n 1 (embed 0) = iota.
  by apply/funext => x; exact: subgraph_right_inclusion_zero.
have hLoc : @is_locally_metric_lipschitz R (real_norm_metric_space hNZ)
    (real_norm_metric_space hNX) setT
    (@current_cartesian_right_point_inclusion R n 1 (embed 0)).
  by rewrite hIncl; exact: subgraph_zero_lipschitz.
rewrite -(@current_compact_lipschitz_pushforward_smooth R h2 n (n + 1) n setT
  AB hFullZ hAB _ _ hLoc K S hK).
rewrite -(@CurrentFlatLipschitzPushforward.compact_value R h2 n (n + 1) n
  setT AB hFullZ hAB _ _ hLoc S subgraph_open_cube_flat K hK).
rewrite (@subgraph_target_transport R h2 n (n + 1) n setT AB setT hFullZ hAB
  hFullX _ _ _ (fun _ _ => Logic.I) hLoc hLoc).
exact: (@current_flat_lipschitz_pushforward_domain_agreement R h2 n (n + 1)
  n setT setT hFullZ hFullX _ iota _ (fun _ _ => Logic.I) hLoc
  subgraph_zero_lipschitz (fun x _ => subgraph_right_inclusion_zero x)).
Qed.

End SubgraphBoxTop.
