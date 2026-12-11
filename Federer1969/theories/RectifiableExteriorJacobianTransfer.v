(** Federer (1969), 4.1.30, p. 388:
    the actual chart differential transfers exterior
    values and satisfies the printed Jacobian product.
    Reuse 3.2.20's intrinsic partial exterior norm;
    no ambient extension of ap Dg is chosen. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLinearJacobian PartialFunctionUP PartialExteriorNormUP
  PartialExteriorNormLaws PartialExteriorTopChart
  ExteriorGrading ExteriorMaps PartialExteriorMapUP PartialExteriorMapSealed
  PartialExteriorChartTransfer.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [rectifiable_exterior_jacobian_chart_transfer]: the
    first and third transfer displays in
    4.1.30, p. 388. An injective source
    chart has positive Jacobian in every degree,
    including the empty product in dimension zero. *)
Theorem rectifiable_exterior_jacobian_chart_transfer
    (R:realType) m n nu
    (D:Hom (R_n R m) (R_n R n))
    (H:Hom (R_n R m) (R_n R nu))
    (d:partial_function (R_n R n) (R_n R nu))
    (hLinear:has_partial_linear_representative d) (j:R):
  injective D->
  (forall v w,partial_function_graph d v w<->exists z,D z=v /\ H z=w)->
  is_partial_exterior_norm m d j->
  euclidean_linear_jacobian m H=j*euclidean_linear_jacobian m D /\
  forall zeta,partial_function_graph
    (@PartialExteriorMaps.value R (R_n R n) (R_n R nu) m d hLinear)
    (exterior_power_map (hom_as_linear D) m zeta)
    (exterior_power_map (hom_as_linear H) m zeta).
Proof.
move=>hInjective hGraph hNorm;split.
- have hCanonical:=@partial_exterior_norm_injective_chart R m n nu D H d
    hInjective hGraph.
  have hJ:=@partial_exterior_norm_unique R n nu m d j
    (euclidean_linear_jacobian m H/euclidean_linear_jacobian m D) hNorm hCanonical.
  have hPositive:0<euclidean_linear_jacobian m D:=
    (@euclidean_linear_jacobian_top_positive R m n D).2 hInjective.
  rewrite hJ divfK;first reflexivity;exact:lt0r_neq0 hPositive.
- apply:(@partial_exterior_chart_transfer R (R_n R m) (R_n R n)
    (R_n R nu) m D H d hLinear)=>z.
  apply:(hGraph (D z) (H z)).2;exists z;by split.
Qed.
