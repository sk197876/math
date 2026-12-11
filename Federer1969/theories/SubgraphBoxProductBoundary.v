(** Federer (1969), 4.5.9, proof of (1), p. 486: the boundary of the
    box current through 4.1.8, p. 360.  With S = E^n restricted
    (-r, r)^n and I = E^1 restricted (-c, 0), boundary(S x I) differs
    from (-1)^n S x delta_0 by a current supported in the set of the y
    with r <= |(y_1, ..., y_n)| or y_(n+1) = -c (the sides and the
    bottom of the box).  Supplied proof detail for "partial[E^n x
    (E^1 restricted {t : t <= 0})] = (-1)^n E^n x delta_0". *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading CurrentSpaces
  CurrentBoundary CurrentBoundarySupport CurrentSupportLinearUnion
  CurrentSupportExtensionality CurrentDegreeTransportIdentity
  CurrentDegreeTransport CurrentDegreeTransportComposition
  CurrentBoundaryDegreeTransport CurrentDegreeTransportSupport
  EuclideanCharacteristicCurrent OpenEuclideanCharacteristicCurrent
  CurrentOpenRestriction CurrentOpenRestrictionIdentity
  CurrentCharacteristicBoundarySupport EuclideanCartesianMap
  CurrentCartesianDomain CurrentCartesianProductSealed
  CurrentCartesianProductBilinear CurrentCartesianSupportUpper
  CurrentCartesianBoundaryPositive CurrentCartesianBoundarySecondZero
  CurrentDirac DiracCurrentBounds OrientedSegmentCurrentUP
  OrientedSegmentCurrentSealed OrientedSegmentCurrentBoundary
  ScalarOrientedSegmentInterval EuclideanOneCoordinate RealMetricBackground
  EuclideanCoordinateMetric MetricClosedBalls EuclideanLebesgueDimensions
  MeasureUP EuclideanBlockCoordinates SubgraphBoxProduct.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [subgraph_cube_boundary_support]: spt boundary(E^n
    restricted (-r, r)^n) lies in {x : r <= |x|}, Federer 4.5.9, proof
    of (1), p. 486 (spt boundary(E^n restricted A) is contained in the
    closures of A and of its complement, 4.1.26, p. 384).  Supporting
    lemma (supplied proof detail). *)
Lemma subgraph_cube_boundary_support (R : realType) (h2 : (1 + 1 : R) != 0)
    i (r : R) (hr : 0 < r) (x : R_n R i.+1) :
  @current_support R h2 i.+1 (fun _ => True)
    (fun y _ => norm_full_domain_interior
      (inner_norm (@euclidean_inner_productP R i.+1)) y) i
    (@current_boundary R h2 i.+1 i (fun _ => True)
      (fun y _ => norm_full_domain_interior
        (inner_norm (@euclidean_inner_productP R i.+1)) y)
      (@euclidean_characteristic_current R h2 i.+1
        (@subgraph_open_cube R i.+1 r)
        (@subgraph_open_cube_measurable R i.+1 r hr))) x ->
  r <= inner_norm (@euclidean_inner_productP R i.+1) x.
Proof.
move=> /euclidean_characteristic_boundary_support [_ hx].
rewrite leNgt; apply/negP => hxr.
pose MT := real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R i.+1)).
pose o : MT := (0 : R_n R i.+1).
have hO := @metric_open_ball_open R MT o r.
have hxO : [set y | mdist o y < r] x.
  by rewrite /= real_norm_metric_distanceE /o sub0r inner_normN.
have [y [hy hyO]] := hx _ (open_nbhs_nbhs (conj hO hxO)).
apply: hy => k; move: hyO; rewrite /= real_norm_metric_distanceE /o sub0r.
rewrite inner_normN => hyr.
have := le_lt_trans (euclidean_coordinate_norm_bound k y) hyr.
by rewrite ltr_norml.
Qed.

(** Source for [subgraph_support_scale]: spt(a T) is contained in spt T
    (4.1.7, p. 356), as used in Federer 4.5.9, proof of (1), p. 486.
    Supporting lemma. *)
Lemma subgraph_support_scale (R : realType) (h2 : (1 + 1 : R) != 0) N k
    (U : set (R_n R N))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R N)) U x)
    a (T : @current_space R h2 N U hU k) :
  @current_support R h2 N U hU k (a *: T) `<=` @current_support R h2 N U hU k T.
Proof.
move=> y hy; have := @current_support_linear_union R h2 N k U hU a T 0 y.
rewrite addr0 => /(_ hy) [//|h0].
by case: ((@current_empty_support_iff_zero R h2 N k U hU 0).2 (erefl _) y h0).
Qed.

(** Source for [subgraph_transport_proof]: the identification of equal
    degrees does not depend on the proof of the equation (4.1.7,
    p. 356), as used in Federer 4.5.9, proof of (1), p. 486.
    Supporting lemma. *)
Lemma subgraph_transport_proof (R : realType) (h2 : (1 + 1 : R) != 0) N
    (U : set (R_n R N))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R N)) U x)
    a b (e e' : a = b) (T : @current_space R h2 N U hU a) :
  @current_degree_transport R h2 N U hU a b e T =
  @current_degree_transport R h2 N U hU a b e' T.
Proof. by rewrite (eq_irrelevance e e'). Qed.

(** Source for [subgraph_transport_add]: the identification of equal
    degrees is linear (4.1.7, p. 356), as used in Federer 4.5.9, proof
    of (1), p. 486.  Supporting lemma. *)
Lemma subgraph_transport_add (R : realType) (h2 : (1 + 1 : R) != 0) N
    (U : set (R_n R N))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R N)) U x)
    a b (e : a = b) s (T T' : @current_space R h2 N U hU a) :
  @current_degree_transport R h2 N U hU a b e (s *: T + T') =
  s *: @current_degree_transport R h2 N U hU a b e T +
  @current_degree_transport R h2 N U hU a b e T'.
Proof. exact: hom_linear. Qed.

Section SubgraphBoxProductBoundary.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation W := (R_n R 1).
Local Notation X := (R_n R (n + 1)).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NW := (inner_norm (@euclidean_inner_productP R 1)).
Local Notation hFullZ :=
  (fun (x : Z) (_ : True) => norm_full_domain_interior NZ x).
Local Notation hFullW :=
  (fun (x : W) (_ : True) => norm_full_domain_interior NW x).
Local Notation AB := (@euclidean_cartesian_set R n 1 setT setT).
Local Notation hAB := (@current_cartesian_domain_open R n 1 (fun _ => True)
  (fun _ => True) hFullZ hFullW).
Local Notation CTr := (@current_degree_transport R h2 (n + 1) AB hAB).
Local Notation bdC k := (@current_boundary R h2 (n + 1) k AB hAB).
Local Notation spt k := (@current_support R h2 (n + 1) AB hAB k).
Local Notation Prod i j := (@CartesianCurrentProduct.value R h2 n 1 i j
  setT setT hFullZ hFullW).
Local Notation delta := (@dirac_current R h2 1 (fun _ => True) hFullW).
Local Notation embed := (@euclidean_one_embed R).
Variables r c : R.
Hypothesis hr : 0 < r.
Hypothesis hc : 0 < c.
Local Notation Qo := (@subgraph_open_cube R n r).
Local Notation hQo := (@subgraph_open_cube_measurable R n r hr).
Local Notation Io := (@euclidean_one_project R @^-1`
  (`]- c, 0[ : set (real_line_metric R))).
Local Notation hIo := (@scalar_segment_interval_measurable R (- c) 0).
Local Notation S := (@open_euclidean_characteristic_current R h2 n setT
  hFullZ Qo hQo).
Local Notation I := (@open_euclidean_characteristic_current R h2 1 setT
  hFullW Io hIo).

(** Source for [subgraph_interval_boundary]: boundary(E^1 restricted
    (-c, 0)) = delta_0 - delta_(-c), Federer 4.5.9, proof of (1),
    p. 486 (4.1.8, p. 362, and the oriented segment of 4.1.9).
    Supporting lemma. *)
Lemma subgraph_interval_boundary :
  @current_boundary R h2 1 0 (fun _ => True) hFullW I =
  delta (embed 0) - delta (embed (- c)).
Proof.
rewrite /open_euclidean_characteristic_current.
rewrite current_open_restriction_identity.
rewrite -(@scalar_oriented_segment_interval_current R h2 (- c) 0).
  exact: oriented_segment_current_boundary.
by rewrite oppr_lt0.
Qed.

(** Source for [subgraph_box_top]: (E^n restricted (-r, r)^n) x
    delta_0 on R^n x R^1, Federer 4.5.9, proof of (1), p. 486 ("E^n x
    delta_0"), localised.  Definition (supplied proof detail). *)
Definition subgraph_box_top : @current_space R h2 (n + 1) AB hAB n :=
  CTr (addn0 n) (Prod n 0 S (delta (embed 0))).

(** Source for [subgraph_box_bad]: the sides r <= |(y_1, ..., y_n)| and
    the bottom y_(n+1) = -c of the box, where Federer 4.5.9, proof of
    (1), p. 486, has no boundary since {t : t <= 0} is unbounded.
    Definition (supplied proof detail). *)
Definition subgraph_box_bad : set (R_n R (n + 1)) :=
  [set y | r <= NZ (euclidean_block_split y).1 \/
    (euclidean_block_split y).2 = embed (- c)].

(** Source for [subgraph_box_boundary_split]: spt[boundary(S x I) -
    (-1)^n S x delta_0] lies in the sides and the bottom of the box,
    Federer 4.5.9, proof of (1), p. 486 ("partial[E^n x (E^1 restricted
    {t : t <= 0})] = (-1)^n E^n x delta_0", 4.1.8, p. 360), localised.
    Supporting lemma (supplied proof detail). *)
Lemma subgraph_box_boundary_split :
  spt n (bdC n (CTr (addn1 n) (Prod n 1 S I)) - (-1) ^+ n *: subgraph_box_top)
    `<=` subgraph_box_bad.
Proof.
have hdelta : forall y, spt n (CTr (addn0 n) (Prod n 0 S
    (delta (embed (- c))))) y -> subgraph_box_bad y.
  move=> y; rewrite current_degree_transport_support.
  move=> /current_cartesian_support_upper [_ /= hy]; right.
  exact: (@dirac_current_support_subset R h2 1 (fun _ => True) hFullW _
    Logic.I _ hy).
rewrite /subgraph_box_top /subgraph_box_bad /= in hdelta *.
move: hdelta; case: n => [|i] /= hdelta.
  have -> : addn1 0 = addnS 0 0 by exact: eq_irrelevance.
  rewrite current_cartesian_boundary_second_zero subgraph_interval_boundary.
  rewrite [delta (embed 0) - _]addrC -[- delta _]scaleN1r.
  rewrite current_cartesian_product_second_linear.
  rewrite current_degree_transport_identity in hdelta.
  rewrite current_degree_transport_identity expr0 scale1r addrK.
  by move=> y /subgraph_support_scale /hdelta.
rewrite (subgraph_transport_proof (addn1 i.+1)
  (eq_trans (addSn i 1) (congr1 succn (addn1 i)))).
rewrite -current_degree_transport_composition.
rewrite -current_boundary_degree_transport.
rewrite current_cartesian_boundary_positive subgraph_interval_boundary.
rewrite [delta (embed 0) - _]addrC -[- delta _]scaleN1r.
rewrite current_cartesian_product_second_linear.
rewrite [_ + _ *: _]addrC !subgraph_transport_add.
rewrite !current_degree_transport_composition.
rewrite !(subgraph_transport_proof _ (addn0 i.+1)).
rewrite scalerDr addrAC addrK scalerA.
move=> y /current_support_linear_union [/hdelta //|].
rewrite current_degree_transport_support.
move=> /current_cartesian_support_upper [/= hy _]; left.
move: hy; rewrite /open_euclidean_characteristic_current.
rewrite current_open_restriction_identity.
exact: subgraph_cube_boundary_support.
Qed.

End SubgraphBoxProductBoundary.
