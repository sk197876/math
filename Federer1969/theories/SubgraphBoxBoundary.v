(** Federer (1969), 4.5.9, proof of (1), p. 486: the boundary step of
    "S = (-1)^n boundary h_#(E^(n+1) restricted {y : y_(n+1) <= 0}) =
    h_#[(-1)^n boundary(E^(n+1) restricted {y : y_(n+1) <= 0})]",
    localised to the box A of SubgraphBoxRegion: (E^(n+1) restricted
    G)(d psi) = [h~_# boundary(E^(n+1) restricted A)](psi) whenever d
    psi vanishes off U(0, r) (4.1.14, p. 371).  Supplied proof
    detail. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  ExteriorGrading AlternatingForms AlternatingPairing Bilinear CurrentSpaces
  CurrentDensityAction EuclideanCharacteristicCurrent
  EuclideanLebesgueDimensions MeasureUP MeasureIntegralUP
  MeasureIntegralUniqueness RealSubsetIntegralGraph MetricDiameter
  LipschitzUP LipschitzBasic CurrentFlatLipschitzPushforwardSealed
  CharacteristicFunctionUP CharacteristicFunctionSealed
  CurrentBoundedCharacteristicFlat FiniteExteriorPowers NormalTopSlab
  CoveringFamilyUP CoveringFamilyLaws MetricBoundedClosureLaws
  MetricClosedBalls TopologicalBorel EuclideanDistributionMeasureContext
  ClosedCoordinateBoxConvex ClosedCoordinateBoxGeometry
  EuclideanBlockCoordinates SubgraphCurrentHead SubgraphCurrentRegionBorel
  SubgraphGraphMap SubgraphShearLipschitz SubgraphShearImage
  SubgraphLipschitzModification SubgraphBoxRegion
  CurrentBoundary CurrentDegreeTransport CurrentLocallyFlatBoundary
  CurrentFlatLipschitzPushforwardBasic CurrentFlatLipschitzPushforwardBoundary
  CurrentTestExteriorDerivative FlatCurrentsUP SubgraphBoxAction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphBoxBoundary.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation X := (R_n R (n + 1)).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R (n + 1))).
Local Notation EX := (inner_metric_space (@euclidean_inner_productP R (n + 1))).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation top :=
  (e_lambda (@coordinate_basis R (n + 1)) (ord_tuple (n + 1))).
Local Notation Leb := (@euclidean_lebesgue_measure R (n + 1)).
Local Notation C k := (@current_space R h2 (n + 1) Full hFull k).
Local Notation DT k := (@current_test_space R h2 (n + 1) Full hFull k).
Local Notation tv k := (@current_test_value R h2 (n + 1) Full hFull k).
Local Notation action k := (@current_value R h2 (n + 1) Full hFull k).
Local Notation Flat k := (@is_flat_current R h2 (n + 1) k Full hFull).
Local Notation CTr := (@current_degree_transport R h2 (n + 1) Full hFull).
Local Notation Tr := (@current_test_degree_transport R h2 (n + 1) Full hFull).
Local Notation bd k := (@current_boundary R h2 (n + 1) k Full hFull).
Local Notation dT k :=
  (@current_test_exterior_derivative R h2 (n + 1) k Full hFull).

Variable f : Z -> R.
Hypothesis hLip : @is_locally_metric_lipschitz R (real_norm_metric_space hNZ)
  (real_norm_metric_space hNA) setT f.
Variable r : R.
Hypothesis hr : 0 < r.
Variable c : R.
Hypothesis hc : forall x, NZ x < r -> `|f x| + r <= c.
Local Notation ft := (subgraph_lipschitz_modification f r).
Variable L : R.
Hypothesis hL : 0 <= L.
Hypothesis hf : forall y z, `|ft y - ft z| <= L * NZ (y - z).
Local Notation a := (subgraph_box_lower n r c).
Local Notation b := (subgraph_box_upper n r).
Local Notation A := (closed_coordinate_box a b).

Local Notation h := (subgraph_shear ft).
Local Notation hLoc := (@metric_lipschitz_is_local R
  (real_norm_metric_space hNX) (real_norm_metric_space hNX) setT h
  (subgraph_shear_metric_lipschitz hL hf)).
Local Notation hI := (fun (x : X) (_ : True) => Logic.I).
Local Notation Push k := (@CurrentFlatLipschitzPushforward.value R h2
  (n + 1) (n + 1) k Full Full hFull hFull h hI hLoc).
Local Notation hG := (subgraph_current_region_measurable f).1.
Local Notation E := (@euclidean_characteristic_current R h2 (n + 1) A
  (@subgraph_box_measurable R n r c)).
Local Notation hE := (@current_bounded_characteristic_flat R h2 (n + 1) A
  (@subgraph_box_measurable R n r c) (subgraph_box_bounded hr hc)).

(** Source for [subgraph_pushforward_degree_transport]: identifying the
    equal degrees a = b commutes with the flat image h~_# of 4.1.14,
    p. 371, as used for the degrees n + 1 = n.+1 in Federer 4.5.9,
    proof of (1), p. 486.  Supporting lemma. *)
Lemma subgraph_pushforward_degree_transport k l (e : k = l) (T : C k)
    (hT : Flat k T) (hT' : Flat l (CTr e T)) (phi : DT l) :
  action l (Push l (CTr e T) hT') phi =
  action k (Push k T hT) (Tr (esym e) phi).
Proof.
case: l / e in hT' phi *.
by rewrite (@current_flat_lipschitz_pushforward_congruence R h2 (n + 1)
  (n + 1) k Full Full hFull hFull h hI hLoc _ _ hT' hT erefl).
Qed.

(** Source for [subgraph_flat_degree_transport]: identifying equal
    degrees k = l keeps flatness (4.1.12, p. 367), as used for n + 1 =
    n.+1 in Federer 4.5.9, proof of (1), p. 486.  Supporting lemma. *)
Lemma subgraph_flat_degree_transport k l (e : k = l) (T : C k) :
  Flat k T -> Flat l (CTr e T).
Proof. by case: l / e. Qed.

(** Source for [subgraph_box_transport_flat]: E^(n+1) restricted A is
    flat in degree n.+1 = n + 1, Federer 4.5.9, proof of (1), p. 486
    (4.1.24, p. 382).  Supporting lemma. *)
Lemma subgraph_box_transport_flat : Flat n.+1 (CTr (addn1 n) E).
Proof. exact: subgraph_flat_degree_transport hE. Qed.

(** Source for [subgraph_box_boundary_pushforward]: h~_# boundary
    (E^(n+1) restricted A), Federer 4.5.9, proof of (1), p. 486 (4.1.14,
    p. 371), localised.  Definition (supplied proof detail). *)
Definition subgraph_box_boundary_pushforward : C n :=
  Push n (bd n (CTr (addn1 n) E))
    (flat_current_boundary subgraph_box_transport_flat).

(** Source for [subgraph_box_boundary_action]: (E^(n+1) restricted
    G)(d psi) = [h~_# boundary(E^(n+1) restricted A)](psi) for psi with
    d psi vanishing off U(0, r), Federer 4.5.9, proof of (1), p. 486
    ("S = (-1)^n boundary h_#(...) = h_#[(-1)^n boundary(...)]", 4.1.14,
    p. 371), localised.  Supporting lemma (supplied proof detail). *)
Lemma subgraph_box_boundary_action (psi : DT n) :
  (forall y, r <= NX y ->
    tv (n + 1) (Tr (esym (addn1 n)) (dT n psi)) y = 0) ->
  action (n + 1) (@euclidean_characteristic_current R h2 (n + 1) _ hG)
    (Tr (esym (addn1 n)) (dT n psi)) =
  action n subgraph_box_boundary_pushforward psi.
Proof.
move=> hpsi; rewrite (subgraph_box_region_action hLip hr hc hL hf hpsi).
rewrite /subgraph_box_boundary_pushforward.
rewrite -(@current_flat_lipschitz_pushforward_boundary R h2 (n + 1) (n + 1)
  n Full Full hFull hFull h hI hLoc _ subgraph_box_transport_flat).
rewrite current_boundary_evaluation.
by rewrite (subgraph_pushforward_degree_transport hE).
Qed.

End SubgraphBoxBoundary.
