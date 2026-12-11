(** Federer (1969), 4.1.30, p. 388:
    the second and third transfer displays cancel
    the positive chart Jacobian. This gives exactly
    the normalized summand for ap Dg. No
    cancellation of the possibly zero image Jacobian
    is used; critical values retain their original domain. *)
From mathcomp Require Import all_boot all_order all_algebra reals.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLinearJacobian ExteriorGrading ExteriorMaps PartialFunctionUP
  PartialExteriorNormUP PartialExteriorMapUP PartialExteriorMapSealed
  RectifiableExteriorJacobianTransfer.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [rectifiable_exterior_scaled_chart_transfer]: the
    displayed identities Lambda_m D(G composed with f)zeta
    equals J_m f times Lambda_m ap Dg xi,
    and J_m(G composed with f)=ap J_m g
    times J_m f, in 4.1.30, p. 388.
    Its last equality is the printed normalized transfer. *)
Theorem rectifiable_exterior_scaled_chart_transfer
    (R:realType) m n nu
    (D:Hom (R_n R m) (R_n R n))
    (H:Hom (R_n R m) (R_n R nu))
    (d:partial_function (R_n R n) (R_n R nu))
    (hLinear:has_partial_linear_representative d) (j:R)
    (zeta:exterior_power (R_n R m) m) (xi:exterior_power (R_n R n) m):
  injective D->
  (forall v w,partial_function_graph d v w<->exists z,D z=v /\ H z=w)->
  is_partial_exterior_norm m d j->
  exterior_power_map (hom_as_linear D) m zeta=euclidean_linear_jacobian m D*:xi->
  exists z:exterior_power (R_n R nu) m,
    partial_function_graph (@PartialExteriorMaps.value R (R_n R n) (R_n R nu)
      m d hLinear) xi z /\
    exterior_power_map (hom_as_linear H) m zeta=euclidean_linear_jacobian m D*:z /\
    euclidean_linear_jacobian m H=j*euclidean_linear_jacobian m D /\
    (euclidean_linear_jacobian m H)^-1*:
      exterior_power_map (hom_as_linear H) m zeta=j^-1*:z.
Proof.
move=>hInjective hGraph hNorm hInput.
have[hJac hExterior]:=@rectifiable_exterior_jacobian_chart_transfer R m n nu
  D H d hLinear j hInjective hGraph hNorm.
pose c:=euclidean_linear_jacobian m D.
have hCPositive:0<c:=(@euclidean_linear_jacobian_top_positive R m n D).2 hInjective.
have hCNonzero:c!=0:=lt0r_neq0 hCPositive.
pose z:=c^-1*:exterior_power_map (hom_as_linear H) m zeta.
have hValue:=partial_exterior_map_scale
  (@PartialExteriorMaps.laws R (R_n R n) (R_n R nu) m d hLinear)
  c^-1 (hExterior zeta).
rewrite hInput scalerA mulVf // scale1r in hValue.
exists z;split;first exact:hValue.
split.
- by rewrite /z scalerA mulfV // scale1r.
split;first exact:hJac.
by rewrite hJac invfM /z scalerA.
Qed.
