(** Federer (1969), 4.2.13--14, pp. 410--411, modulo nu in
    4.2.26, p. 431. The actual ordinary images and straight
    homotopies have support in a fixed ball whenever the maps
    satisfy uniform displacement on the source compact. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentSpaces
  CurrentSupportGeometry FlatCurrentFinite
  MetricClosedBalls AdmissibleDeformationUP AdmissibleDeformationLimit
  AdmissibleDeformationPushforward AdmissibleDeformationPushforwardValue
  AdmissibleDeformationChainLimit AdmissibleDeformationChainValue
  IntegralGeometricDeformationCore.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuGeometricOrdinarySupport.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation spt p := (@current_support R h2 n Full hFull p).
Variable v : X -> R.
Hypothesis hv : is_admissible_weight v.
Hypothesis hv1 : forall x, v x <= 1.
Variable f : X -> X.
Hypothesis hf : is_admissible_function v f.
Local Notation hid := (@integral_geometric_identity_admissible R n v hv hv1).
Local Notation W := (admissible_domain v).
Local Notation adm p := (@is_admissible_degree_current R h2 n v p).
Local Notation Push p T hT :=
  (@admissible_degree_pushforward R h2 n n v hv f hf p T hT).
Local Notation H p T hT :=
  (@admissible_degree_deformation_chain R h2 n n v hv
    f (fun x : X => x) hf hid p T hT).
Local Notation ball c := (@metric_closed_ball R XT (0 : XT) c).

(** Source for [nu_deformation_integral_geometric_push_supported]:
    the 4.2.2 pushforward in Federer pp. 397--398 is supported
    in any of the prescribed common target balls. *)
Lemma nu_deformation_integral_geometric_push_supported p (T : C p)
    (hT : adm p T) c :
  (forall x, W x -> spt p T x -> NX (f x) <= c) ->
  spt p (Push p T hT) `<=` ball c.
Proof.
move=> hC.
have [S [hS hLim]] := @admissible_image_limit_exists R h2 n n v hv f hf
  p T hT c hC.
rewrite /admissible_degree_pushforward (admissible_limit_eq hLim).
exact: flat_current_supported_support hS.
Qed.

(** Source for [nu_deformation_integral_geometric_homotopy_supported]:
    the straight 4.2.2 homotopy in Federer pp. 397--398 is
    supported in the common ball of its two endpoint maps. *)
Lemma nu_deformation_integral_geometric_homotopy_supported p (T : C p)
    (hT : adm p T) c :
  (forall x, W x -> spt p T x -> NX (f x) <= c /\ NX x <= c) ->
  spt p.+1 (H p T hT) `<=` ball c.
Proof.
move=> hC.
have [S [hS hLim]] := @admissible_chain_image_limit_exists R h2 n n v hv
  f (fun x => x) hf hid p T hT c hC.
rewrite /admissible_degree_deformation_chain (admissible_limit_eq hLim).
exact: flat_current_supported_support hS.
Qed.
End NuGeometricOrdinarySupport.
