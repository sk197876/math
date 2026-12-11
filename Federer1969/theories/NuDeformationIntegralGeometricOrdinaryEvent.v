(** Federer (1969), 4.2.13, p. 410, modulo nu in 4.2.26, p. 431.
    Countably many ordinary currents are simultaneously admissible
    after one translation in the rotated chart. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct InnerMetric CurrentSpaces
  CurrentBoundary CurrentMassSealed NormalCurrentsUP IntegralCurrentClassesUP
  IntegralCurrentAlgebra IntegralCurrentInclusions RectifiableCurrentBasic
  MeasureAlmostUP MeasureAlmostBasic MeasureUP MeasureBasic
  EuclideanLebesgueDimensions
  CubicalRetractionSymmetry SmoothCompactSet AdmissibleDeformationUP
  IntegralGeometricDeformationMap NuDeformationPairedTranslationAdmissible
  NuDeformationIntegralGeometricChartFamilies
  NuDeformationIntegralGeometricAdmissible.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuGeometricOrdinaryEvent.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm ip).
Local Notation ET := (inner_metric_space ip).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation Bd d := (@current_boundary R h2 n d Full hFull).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation Cube := (@cubical_unit_cube R n).
Variables g gi : Hom X X.
Hypothesis hg : forall x, NX (g x) = NX x.
Hypothesis hgi : forall x, NX (gi x) = NX x.
Hypotheses (hgK : cancel g gi) (hgiK : cancel gi g).
Variable eps : R.
Hypothesis heps : 0 < eps.
Local Notation Adm m p a P := (@is_admissible_degree_current R h2 n
  (integral_geometric_weight g eps a m) p P).
Variable K : smooth_compact_set (inner_norm_real_norm ip) Full.
Local Notation Intg d := (@is_integral_current_supported_in R h2 n
  Full hFull d K).

(** Source for [integral_chart_admissible_almost]: the rotated weights in
    Federer 4.2.13, p. 410, are integrable together for a finite list
    of ordinary currents by the translation estimate 4.2.7(1). *)
Local Lemma integral_chart_admissible_almost m d (Ps : seq (C d)) :
  (0 < n)%N -> (d <= m <= n)%N -> (forall P, P \in Ps -> Intg d P) ->
  measure_almost_everywhere_on Leb Cube
    [set a | forall P, P \in Ps -> Adm m d a P].
Proof.
move=> hn /andP [hd hm]; elim: Ps=> [|P Ps ih] hIntegral.
  apply/measure_almost_everywhere_on_implication.
  apply: (measure_almost_everywhere_mono (euclidean_lebesgue_is_measure R n)
    _ (measure_almost_everywhere_true (euclidean_lebesgue_is_measure R n))).
  by move=> a _ _ Q; rewrite in_nil.
have hP := hIntegral P (mem_head _ _).
have hNormal := (integral_current_normal_supported hP).1.
have hFin := rectifiable_current_finite_mass
  (integral_current_is_rectifiable_supported hP).
have hFirst := @nu_deformation_integral_geometric_chart_finite_almost R h2 n
  g gi hg hgi hgK hgiK eps heps d P hNormal.1.1 (leq_trans hd hm) hFin.
have hCons Q : Q \in Ps -> Q \in P :: Ps.
  by move=> hQ; rewrite in_cons hQ orbT.
have hRest := ih (fun Q hQ => hIntegral Q (@hCons Q hQ)).
have hBoth := nu_deformation_cubical_event_and hFirst hRest.
apply/measure_almost_everywhere_on_implication.
apply: (measure_almost_everywhere_mono (euclidean_lebesgue_is_measure R n)
  _ (proj1 (measure_almost_everywhere_on_implication _ _ _) hBoth)).
move=> a hA hCube Q; have [hW hPs] := hA hCube.
rewrite in_cons; case/orP=> [/eqP ->|hQ]; last exact: hPs Q hQ.
exact: (@nu_deformation_integral_geometric_degree_admissible R h2 n
  g gi hg hgi hgK hgiK eps heps a m d P hNormal hn hd hW).1.
Qed.

Variables j : nat.
Variables (Rs Bs : nat -> C j.+1) (Qs As Cs : nat -> C j).
Local Notation Top i := [:: Rs i; Bs i; Rs i - Bs i].
Local Notation Lower i :=
  [:: Qs i; As i; Cs i; Qs i + As i; Bd j (Rs i - Bs i)].

(** Source for [nu_deformation_integral_geometric_ordinary_event]:
    the 4.2.7(1) choice for each ordinary current in the adjusted
    deformation on p. 431 uses the single conjugated weight from
    Federer 4.2.13, p. 410. *)
Lemma nu_deformation_integral_geometric_ordinary_event :
  (j.+1 <= n)%N ->
  (forall i, Intg j.+1 (Rs i)) -> (forall i, Intg j.+1 (Bs i)) ->
  (forall i, Intg j.+1 (Rs i - Bs i)) ->
  (forall i, Intg j (Qs i)) -> (forall i, Intg j (As i)) ->
  (forall i, Intg j (Cs i)) ->
  measure_almost_everywhere_on Leb Cube [set a | forall i,
    (forall P : C j.+1, P \in Top i -> Adm j.+1 j.+1 a P) /\
    (forall P : C j, P \in Lower i -> Adm j.+1 j a P)].
Proof.
move=> hj hR hB hRB hQ hA hC.
have hn : (0 < n)%N := leq_trans (ltn0Sn j) hj.
have hTop i P : P \in Top i -> Intg j.+1 P.
  rewrite !in_cons in_nil orbF.
  by case/orP=> [/eqP ->|/orP [/eqP ->|/eqP ->]].
have hLower i P : P \in Lower i -> Intg j P.
  rewrite !in_cons in_nil orbF.
  case/orP=> [/eqP -> //|/orP [/eqP -> //|/orP [/eqP -> //|]]].
  case/orP=> [/eqP ->|/eqP ->].
  - exact: integral_current_add_supported (hQ i) (hA i).
  - exact: integral_current_boundary_supported (hRB i).
apply: nu_deformation_countable_cubical_event=> i.
apply: nu_deformation_cubical_event_and.
- exact: (integral_chart_admissible_almost hn (introT andP (conj (leqnn _) hj))
    (hTop i)).
exact: (integral_chart_admissible_almost hn (introT andP (conj (leqnSn _) hj))
  (hLower i)).
Qed.
End NuGeometricOrdinaryEvent.
