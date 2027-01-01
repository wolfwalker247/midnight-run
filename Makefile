TARGET = midnightrun
OBJS = main.o
CFLAGS = -O2 -G0 -Wall
LIBS = -lpspgum -lpspgu -lm

EXTRA_TARGETS = EBOOT.PBP
PSP_EBOOT_TITLE = Midnight Run

PSPSDK = $(shell psp-config --pspsdk-path)
include $(PSPSDK)/lib/build.mak
