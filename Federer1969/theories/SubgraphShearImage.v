(** Federer (1969), 4.5.9, proof of (1), p. 486: for a Lipschitzian
    f : R^n -> R, the homeomorphism h(y) = (y_1, ..., y_n, y_(n+1) +
    f(y_1, ..., y_n)) is Lipschitzian, and 4.1.26, p. 383, gives
      h_#(E^(n+1) restricted A) = E^(n+1) restricted h(A)
    for every bounded L^(n+1) measurable A, in the form of the density
    action with density 1_{h(A)} e_1 ^ ... ^ e_(n+1).  This is the
    application of 4.1.26 in "use 4.1.26, 4.1.8 to compute S", made for
    a globally Lipschitzian f (the localisation of p. 486 is done by the
    consumers). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  ExteriorGrading AlternatingForms AlternatingPairing CurrentSpaces
  CurrentDensityAction EuclideanCharacteristicCurrent
  EuclideanLebesgueDimensions MeasureUP MetricDiameter LipschitzUP
  LipschitzBasic CurrentFlatLipschitzPushforwardSealed
  CharacteristicFunctionUP CharacteristicFunctionSealed
  CurrentBoundedCharacteristicFlat LipschitzDegreeSealed
  LipschitzDegreeCharacteristicImage FiniteExteriorPowers NormalTopSlab
  CoveringFamilyUP SubgraphGraphMap SubgraphShearLipschitz
  SubgraphShearDegree.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphShearImage.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation X := (R_n R (n + 1)).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R (n + 1))).
Local Notation EX := (inner_metric_space (@euclidean_inner_productP R (n + 1))).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation top :=
  (e_lambda (@coordinate_basis R (n + 1)) (ord_tuple (n + 1))).
Local Notation Leb := (@euclidean_lebesgue_measure R (n + 1)).

Variable f : Z -> R.
Variable L : R.
Hypothesis hL : 0 <= L.
Hypothesis hf : forall y z, `|f y - f z| <= L * NZ (y - z).
Local Notation h := (subgraph_shear f).

(** Source for [subgraph_shear_metric_lipschitz]: h is Lipschitzian
    when f is, with Lip h <= 2 + Lip f, Federer 4.5.9, proof of (1),
    p. 486 (2.2.7, p. 64).  Supporting lemma (supplied proof detail). *)
Lemma subgraph_shear_metric_lipschitz : @is_metric_lipschitz R EX EX setT h.
Proof.
exists (2 + L); split; first by rewrite ltr_wpDr.
split; first by rewrite addr_ge0.
move=> y z _ _; rewrite !inner_metric_distanceE.
exact: subgraph_shear_lipschitz_bound hL hf y z.
Qed.

Variable A : set X.
Hypothesis hA : measure_measurable Leb A.
Hypothesis hBound : @metric_set_bounded R EX A.

(** Source for [subgraph_shear_characteristic_image]: h_#(E^(n+1)
    restricted A) = E^(n+1) restricted h(A) for bounded measurable A,
    by 4.1.26, p. 383, with degree(h|A) = 1_{h(A)}
    ([subgraph_shear_degree]); Federer 4.5.9, proof of (1), p. 486.
    Supporting theorem (supplied proof detail). *)
Theorem subgraph_shear_characteristic_image :
  @is_current_density_action R h2 (n + 1) (n + 1) Leb
    (fun y => CharacteristicFunction.value R (h @` A) y *: top)
    (@CurrentFlatLipschitzPushforward.value R h2 (n + 1) (n + 1) (n + 1)
      Full Full hFull hFull h (fun (x : X) (_ : True) => Logic.I)
      (@metric_lipschitz_is_local R (real_norm_metric_space hNX)
        (real_norm_metric_space hNX) setT h subgraph_shear_metric_lipschitz)
      (@euclidean_characteristic_current R h2 (n + 1) A hA)
      (@current_bounded_characteristic_flat R h2 (n + 1) A hA hBound)).
Proof.
exact: (lipschitz_degree_current_action subgraph_shear_metric_lipschitz
  hA hBound (@subgraph_shear_degree R n f A)).
Qed.
End SubgraphShearImage.
