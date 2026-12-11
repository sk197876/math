(** Federer (1969), 4.1.30, p. 388:
    the full target fibre sum is finite
    whenever the fibre meets the rectifiable nonzero
    carrier in finitely many points and every
    original summand is defined. All other original
    fibre points remain present with zero coefficient. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading CurrentCoefficientNorms PartialFunctionUP
  PartialFunctionExtensionUP PartialFunctionExtensionSealed
  CountingMeasure MappingMultiplicity NonnegativeSum NonnegativeSumSupport
  NonnegativeSumRestriction CurrentAreaFibreSumUP CurrentAreaFibreSumExistence.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_area_fibre_finite_carrier_exists]: the
    original full-fibre vector sum in 4.1.30,
    p. 388. A finite nonzero carrier
    suffices; the fibre itself may be uncountable.
    No value is assigned to an undefined
    differential, including in degree zero. *)
Theorem current_area_fibre_finite_carrier_exists (R:realType)
    (h2:(1+1:R)!=0) (X:choiceType) n m
    (f:X->R_n R n)
    (u:partial_function X (exterior_power (R_n R n) m))
    (W:set X) y:
  (forall x,~W x->partial_function_graph u x 0)->
  (forall x,f x=y->partial_function_domain u x)->
  finite_set [set x|W x /\ f x=y]->
  exists eta,@is_current_area_fibre_sum R X n m f u y eta.
Proof.
move=>hOff hDomain hFinite.
pose V:=exterior_power (R_n R n) m.
pose M:=@current_vector_mass R h2 n m.
pose hM:=@current_vector_mass_real_norm R h2 n m.
pose w:=@PartialFunctionExtension.value X V u 0%R.
pose hW:=@PartialFunctionExtension.laws X V u 0%R.
pose A:set X:=[set x|f x=y].
pose B:set X:=[set x|W x /\ f x=y].
have hPositive x:(0<=(M (w x))%:E)%E by rewrite lee_fin;exact:(real_seminorm_nonnegative hM.1 (w x)).
have hSet:A `&` W=B.
  by apply/seteqP;split=>x [hFirst hSecond];split.
have hOutside:nonnegative_sum (A `\` W) (fun x=>(M (w x))%:E)=0%E.
  apply:nonnegative_sum_zero=>x [hX hNotW].
  have hAt : w x=0 := hW x 0 (@hOff x hNotW).
  have hNormZero : M 0=0 := real_seminorm_zero hM.1.
  by rewrite hAt hNormZero.
have[F hF]:=(@finite_fsetP X B).1 hFinite.
have hMass:(nonnegative_sum A (fun x=>(M (w x))%:E) < +oo)%E.
  rewrite (@nonnegative_sum_split R X A W (fun x=>(M (w x))%:E)
    (fun x _=>hPositive x)) hSet hOutside adde0 hF.
  rewrite nonnegative_sum_finite;last by move=>x _;exact:hPositive.
  by rewrite sumEFin ltry.
exact:(@current_area_fibre_sum_exists R h2 X n m f u w y hW hDomain hMass).
Qed.

(** Source for [current_area_fibre_finite_multiplicity_exists]: the
    finite-multiplicity specialization used in 4.1.30,
    p. 388. The earlier finite Hausdorff-mass
    multiplicity theorem supplies this condition almost
    everywhere; it is not a final hypothesis
    of the rectifiable-current image theorem. *)
Theorem current_area_fibre_finite_multiplicity_exists (R:realType)
    (h2:(1+1:R)!=0) (X:choiceType) n m
    (f:X->R_n R n)
    (u:partial_function X (exterior_power (R_n R n) m))
    (W:set X) y:
  (forall x,~W x->partial_function_graph u x 0)->
  (forall x,f x=y->partial_function_domain u x)->
  (@mapping_multiplicity R X (R_n R n) f W y < +oo)%E->
  exists eta,@is_current_area_fibre_sum R X n m f u y eta.
Proof.
move=>hOff hDomain hMultiplicity.
have hFinite:finite_set [set x|W x /\ f x=y].
  apply:contrapT=>hInfinite.
  have hInfiniteMass:=@counting_measure_infinite R X [set x|W x /\ f x=y] hInfinite.
  change (is_true (@counting_measure R X [set x|W x /\ f x=y] < +oo)%E) in hMultiplicity.
  by rewrite hInfiniteMass ltxx in hMultiplicity.
exact:(@current_area_fibre_finite_carrier_exists R h2 X n m f u W y hOff hDomain hFinite).
Qed.
