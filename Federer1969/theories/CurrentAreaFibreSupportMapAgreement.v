(** Federer (1969), 4.1.30, p. 388:
    changing the source map off the nonzero
    field does not change the full-fibre density.
    Zero coefficients remain actual defined summands;
    the exact signed numerical-sum graph is used. *)
From mathcomp Require Import boolp all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading AlternatingForms AlternatingPairing PairingLinear
  PartialFunctionUP PartialFunctionBasic PartialFunctionPostcomposition
  PartialFunctionExtensionUP PartialFunctionExtensionSealed PartialFunctionExtensionality
  PartialFibreNumericalSum NumericalSum NumericalSumZeroOffSet
  CurrentAreaFibreSumUP CurrentAreaFibreSumEvaluations CurrentAreaFibreDensitySealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_area_fibre_sum_support_map_change]:
    the original fibre equation in 4.1.30,
    p. 388, is unchanged if the maps
    agree on W and every coefficient off W
    is defined and zero. The new fibre
    retains every original input, with no totalisation
    of an undefined coefficient on W. *)
Theorem current_area_fibre_sum_support_map_change (R:realType)
    (X:choiceType) n m (f g:X->R_n R n)
    (u:partial_function X (exterior_power (R_n R n) m)) (W:set X) y eta:
  (forall x,~W x->partial_function_graph u x 0)->
  (forall x,W x->f x=g x)->
  @is_current_area_fibre_sum R X n m f u y eta->
  @is_current_area_fibre_sum R X n m g u y eta.
Proof.
move=>hOff hAgree hSum.
pose V:=exterior_power (R_n R n) m.
pose w:=@PartialFunctionExtension.value X V u 0%R.
pose hW:=@PartialFunctionExtension.laws X V u 0%R.
have hOutside x:~W x->w x=0.
  move=>hX;exact:(hW x 0 (@hOff x hX)).
have hDomain x:g x=y->partial_function_domain u x.
  move=>hPoint;case:(pselect (W x))=>hX.
  - apply:(@current_area_fibre_sum_input_domain R X n m f u y eta hSum x).
    exact:eq_trans (@hAgree x hX) hPoint.
  - exists 0;exact:(@hOff x hX).
have hSets:[set x|f x=y] `&` W=[set x|g x=y] `&` W.
  apply/seteqP;split.
  - move=>x [hPoint hX];split;last exact:hX.
    exact:eq_trans (esym (@hAgree x hX)) hPoint.
  - move=>x [hPoint hX];split;last exact:hX.
    exact:eq_trans (@hAgree x hX) hPoint.
move=>a.
have hF:=@current_area_fibre_sum_extension_evaluations R X n m f u w y eta hW hSum a.
have hZero x:~W x->(pairing (w x) a)%:E=0%E.
  move=>hX;by rewrite (@hOutside x hX) -pairing_leftE linear0.
have hSums:numerical_sum [set x|g x=y] (fun x=>(pairing (w x) a)%:E)=
    numerical_sum [set x|f x=y] (fun x=>(pairing (w x) a)%:E).
  rewrite (@numerical_sum_zero_off_set R X [set x|g x=y] W
    (fun x=>(pairing (w x) a)%:E) (fun x _=>hZero x))
    (@numerical_sum_zero_off_set R X [set x|f x=y] W
    (fun x=>(pairing (w x) a)%:E) (fun x _=>hZero x)) hSets.
  reflexivity.
apply:(@partial_fibre_numerical_sum_graph R X (R_n R n) g
  (@current_area_fibre_pairing_integrand R X n m u a) y (pairing eta a)%:E).2.
exists (fun x=>(pairing (w x) a)%:E);split.
- move=>x hPoint;have[v hValue]:=@hDomain x hPoint.
  exists v;split;first exact:hValue.
  have hAt : w x=v := hW x v hValue.
  by rewrite hAt.
- exact:eq_trans hSums hF.
Qed.

(** Source for [current_area_fibre_sum_support_maps_iff]: exact
    two-way fibre-domain and value agreement under the
    compact-field localization of 4.1.30, p. 388. *)
Theorem current_area_fibre_sum_support_maps_iff (R:realType)
    (X:choiceType) n m (f g:X->R_n R n)
    (u:partial_function X (exterior_power (R_n R n) m)) (W:set X) y eta:
  (forall x,~W x->partial_function_graph u x 0)->
  (forall x,W x->f x=g x)->
  (@is_current_area_fibre_sum R X n m f u y eta<->
    @is_current_area_fibre_sum R X n m g u y eta).
Proof.
move=>hOff hAgree;split.
- exact:(@current_area_fibre_sum_support_map_change R X n m f g u W y eta hOff hAgree).
- exact:(@current_area_fibre_sum_support_map_change R X n m g f u W y eta hOff
    (fun x hx=>esym (@hAgree x hx))).
Qed.

(** Source for [current_area_fibre_density_support_maps_equal]:
    the two actual opaque full-fibre densities have
    identical partial graphs in the source localization
    of 4.1.30, p. 388. This equality
    includes undefined and empty fibres in every degree. *)
Theorem current_area_fibre_density_support_maps_equal (R:realType)
    (h2:(1+1:R)!=0) (X:choiceType) n m (f g:X->R_n R n)
    (u:partial_function X (exterior_power (R_n R n) m)) (W:set X):
  (forall x,~W x->partial_function_graph u x 0)->
  (forall x,W x->f x=g x)->
  @CurrentAreaFibreDensity.value R h2 X n m f u=
    @CurrentAreaFibreDensity.value R h2 X n m g u.
Proof.
move=>hOff hAgree;apply:partial_function_graph_extensionality=>y eta.
rewrite (@CurrentAreaFibreDensity.laws R h2 X n m f u y eta)
  (@CurrentAreaFibreDensity.laws R h2 X n m g u y eta).
exact:(@current_area_fibre_sum_support_maps_iff R X n m f g u W y eta hOff hAgree).
Qed.
