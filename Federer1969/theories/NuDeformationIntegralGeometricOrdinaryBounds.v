(** Federer (1969), 4.2.13, p. 410, modulo nu in 4.2.26, p. 431.
    The ordinary pushforward of each admissible input and its inline
    straight homotopy are bounded by the chosen chart weights. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct InnerMetric CurrentSpaces
  CurrentMassSealed AdmissibleDeformationUP
  AdmissibleDeformationPushforwardValue
  AdmissibleDeformationChainValue DeformationTheoremTranslation
  IntegralGeometricDeformationMap IntegralGeometricDeformationChoice
  IntegralGeometricDeformationCore IntegralGeometricDeformationKill
  CubicalRetractionSymmetry MeasurePushforward NuDeformationTranslationIntegral
  NuDeformationIntegralGeometricAdmissible.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuGeometricOrdinaryBounds.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation ET := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation Ma p := (@CurrentMass.value R h2 n p Full hFull).
Variables g gi : Hom X X.
Hypothesis hg : forall x, NX (g x) = NX x.
Hypothesis hgi : forall x, NX (gi x) = NX x.
Hypotheses (hgK : cancel g gi) (hgiK : cancel gi g).
Variable eps : R.
Hypothesis heps : 0 < eps.
Variable a : X.
Variable m : nat.
Hypothesis hmn : (m < n)%N.
Local Notation Phi := (fun x : ET => (integral_geometric_chart g eps x : ET)).
Local Notation v := (integral_geometric_weight g eps a m).
Local Notation f := (integral_geometric_retraction g gi eps a m).
Local Notation hv := (integral_geometric_weight_admissible hg heps a hmn).
Local Notation hf :=
  (integral_geometric_retraction_admissible hg hgi hgK hgiK heps a hmn).
Local Notation hv1 := (integral_geometric_weight_le1 g eps a hmn).
Local Notation hid := (@integral_geometric_identity_admissible R n v hv hv1).
Local Notation adm p := (@is_admissible_degree_current R h2 n v p).
Local Notation W := (@nu_deformation_weighted_integral R n).
Local Notation wt p T hT := (W (measure_pushforward Phi
  (@deformation_variation R h2 n p T hT.1.1.1)) p a).
Local Notation Push p T hT :=
  (@admissible_degree_pushforward R h2 n n v hv f hf p T hT).
Local Notation H p T hT :=
  (@admissible_degree_deformation_chain R h2 n n v hv
    f (fun x : X => x) hf hid p T hT).

(** Source for [nu_deformation_integral_geometric_ordinary_bounds]:
    the 4.2.13 intermediate estimates in Federer p. 410, with
    the 4.2.7 translation weight on the right so that they apply
    to summable approximation errors for 4.2.26, p. 431. *)
Lemma nu_deformation_integral_geometric_ordinary_bounds p (T : C p)
    (hT : adm p T) :
  (p <= m)%N -> @cubical_unit_cube R n a -> (wt p T hT < +oo)%E ->
  (Ma p (Push p T hT) <= (n%:R ^+ p)%:E * wt p T hT)%E /\
  (Ma p.+1 (H p T hT) <= (2 * Num.sqrt n%:R * eps * n%:R ^+ p)%:E *
    wt p T hT)%E.
Proof.
move=> hpm ha hFin.
have [h0 hW] := @nu_deformation_integral_geometric_chart_weight
  R h2 n g gi hg hgi hgK hgiK eps heps a p T hT.1.1.1 hFin.
have hn : (0 < n)%N := leq_ltn_trans (leq0n _) hmn.
have [_ _ hM] := @admissible_degree_pushforward_limit R h2 n n
  v hv f hf p T hT.
have [_ _ hH] := @admissible_degree_deformation_chain_limit R h2 n n
  v hv f (fun x => x) hf hid p T hT.
split.
  apply: le_trans hM _.
  apply: le_trans (integral_geometric_weight_integral_le hn hpm h0) _.
  apply: lee_wpmul2l hW.
  by rewrite lee_fin exprn_ge0 ?ler0n.
apply: le_trans hH _.
apply: le_trans (integral_geometric_displacement_integral
  hgi hgK heps hmn hpm ha h0) _.
apply: lee_wpmul2l hW.
by rewrite lee_fin !mulr_ge0 ?sqrtr_ge0 ?ler0n ?exprn_ge0 // ltW.
Qed.
End NuGeometricOrdinaryBounds.
